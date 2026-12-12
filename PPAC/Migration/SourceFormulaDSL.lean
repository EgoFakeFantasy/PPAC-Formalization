import Lean
import PPAC.Migration.DeriveRenaming
import PPAC.Migration.SourceSyntax

/-! Named coordinates for PPAC's source language. Every binder still uses
the source AST's final slot. Relation applications use only the naturality
lemmas of the relations actually mentioned. -/
namespace PPAC.Migration.SourceFormulaDSL
open Lean Parser.Term PPAC.Migration.Renaming

declare_syntax_cat sourceArg
syntax ident : sourceArg
syntax num : sourceArg
syntax ident " @ " term:max : sourceArg

declare_syntax_cat sourceRel
syntax:max ident "(" sourceArg,* ")" : sourceRel
syntax:max "(" sourceRel ")" : sourceRel
syntax:max "⊥" : sourceRel
syntax:55 sourceArg " ∈ " sourceArg : sourceRel
syntax:55 sourceArg " = " sourceArg : sourceRel
syntax:51 "¬ " sourceRel:51 : sourceRel
syntax:45 sourceRel:46 " ∧ " sourceRel:45 : sourceRel
syntax:40 sourceRel:41 " ∨ " sourceRel:40 : sourceRel
syntax:35 sourceRel:36 " → " sourceRel:35 : sourceRel
syntax:30 sourceRel:31 " ↔ " sourceRel:30 : sourceRel
syntax:lead "∃ᵥ " ident " : " num ", " sourceRel:0 : sourceRel
syntax:lead "∃ " ident+ ", " sourceRel:0 : sourceRel
syntax:lead "∀ " ident+ ", " sourceRel:0 : sourceRel

private structure Slot where
  name : Name
  value : Term
  depth : Nat
  vector : Bool := false

private def weaken (t : Term) (n : Nat) : MacroM Term := do
  let mut x := t
  for _ in [:n] do x ← `(term| Fin.castSucc $x)
  return x

private def lowerArg (slots : List Slot) (d : Nat) (a : TSyntax `sourceArg) : MacroM Term := do
  match a with
  | `(sourceArg| $x:ident) =>
    if let some s := slots.find? (·.name == x.getId) then
      if s.vector && s.depth != d then
        let v := s.value
        let body ← weaken (← `(term| $v j)) (d-s.depth)
        return ← `(term| (fun j => $body))
      return ← weaken s.value (d-s.depth)
    -- A Bool/Nat/operator parameter is invariant under object renaming.
    return x
  | `(sourceArg| $v:ident @ $i:term) =>
    let some s := slots.find? (·.name == v.getId) |
      Macro.throwErrorAt v "expected a coordinate family"
    unless s.vector do Macro.throwErrorAt v "expected a coordinate family"
    let base := s.value
    return ← weaken (← `(term| $base $i)) (d-s.depth)
  | `(sourceArg| $n:num) => return ⟨n.raw⟩
  | _ => Macro.throwUnsupported

private partial def lower (ambientDim : Term) (slots : List Slot) (d : Nat)
    (f : TSyntax `sourceRel) : MacroM (Term × Array Term) := do
  let arg := lowerArg slots d
  let recHere := lower ambientDim slots d
  let two (ctor : Term) (a b : TSyntax `sourceRel) := do
    let (lhs, leftRules) ← recHere a
    let (rhs, rightRules) ← recHere b
    return (← `(term| $ctor $lhs $rhs), leftRules ++ rightRules)
  let bind (ex : Bool) (xs : Array Ident) (body : TSyntax `sourceRel) := do
    let mut env := slots
    let mut n := ambientDim
    let mut depth := d
    for x in xs do
      let v ← `(term| Fin.last $n)
      depth := depth+1
      env := {name := x.getId, value := v, depth := depth} :: env
      n ← `(term| $n + 1)
    let (body, rules) ← lower n env depth body
    let mut result := body
    for _ in xs do
      if ex then result ← `(term| Source.Formula.ex $result)
      else result ← `(term| Source.Formula.all $result)
    return (result, rules)
  match f with
  | `(sourceRel| ($b)) => recHere b
  | `(sourceRel| ⊥) => return (← `(term| Source.Formula.bot), #[])
  | `(sourceRel| $x:sourceArg ∈ $y:sourceArg) =>
    return (← `(term| Source.Formula.mem $(← arg x) $(← arg y)), #[])
  | `(sourceRel| $x:sourceArg = $y:sourceArg) =>
    return (← `(term| Source.Formula.equal $(← arg x) $(← arg y)), #[])
  | `(sourceRel| ¬ $b) =>
    let (body, rules) ← recHere b
    return (← `(term| Source.Formula.neg $body), rules)
  | `(sourceRel| $a ∧ $b) => two (← `(term| Source.Formula.conj)) a b
  | `(sourceRel| $a ∨ $b) => two (← `(term| Source.Formula.disj)) a b
  | `(sourceRel| $a → $b) => two (← `(term| Source.Formula.imp)) a b
  | `(sourceRel| $a ↔ $b) => two (← `(term| Source.Formula.iff)) a b
  | `(sourceRel| ∃ᵥ $family:ident : $count:num, $b) =>
    -- Resolve the established Horn binder API when this notation is used,
    -- so earlier source-syntax modules need no dependency on the Horn layer.
    let horn (name : String) := mkIdentFrom family
      (Name.str `PPAC.Migration.Internal.HornBinderSyntax name)
    let old := horn "old"
    let fresh := horn "slot"
    let ex := horn "existsMany"
    let mut frame : List Slot := []
    for slot in slots do
      let val := slot.value
      let v ← if slot.vector then do
        let atJ ← weaken (← `(term| $val j)) (d-slot.depth)
        `(term| (fun j => $old $count $atJ))
      else do
        let atOld ← weaken val (d-slot.depth)
        `(term| $old $count $atOld)
      frame := { slot with value := v, depth := 0 } :: frame
    let vals ← `(term| $fresh $count)
    let (matrix, rules) ← lower (← `(term| $ambientDim + $count))
      ({name := family.getId, value := vals, depth := 0, vector := true} :: frame.reverse) 0 b
    let extra : Array Term := #[
      ⟨(horn "existsMany_rename").raw⟩, ⟨(horn "lift_old").raw⟩, ⟨(horn "lift_slot").raw⟩]
    return (← `(term| $ex $count $matrix), extra ++ rules)
  | `(sourceRel| ∃ $xs:ident*, $b) => bind true xs b
  | `(sourceRel| ∀ $xs:ident*, $b) => bind false xs b
  | `(sourceRel| $h:ident($args:sourceArg,*)) =>
    let ts ← args.getElems.mapM arg
    let rule := mkIdentFrom h (h.getId.appendAfter "_rename")
    return (← `(term| $h $ts*), #[⟨rule.raw⟩])
  | _ => Macro.throwUnsupported

/-- The final two context parameters are the source arity and its renamed
arity. Formula coordinates and coordinate families are read from the telescope. -/
syntax (name := sourceRelation) "source_relation " (sourceDeclVisibility)? ident " {" ident+ "} "
    bracketedBinder+ &"via" ident " := " "⟪" sourceRel "⟫" (&"using" "[" ident,* "]")? : command

macro_rules
  | `(source_relation $[$visibility:sourceDeclVisibility]? $name:ident {$dims:ident*} $bs:bracketedBinder* via $r:ident := ⟪$body:sourceRel⟫ $[using [$ruleNames:ident,*]]?) => do
    let some n := dims.back? | Macro.throwError "expected a target context"
    let sourceDims := dims.pop
    let some m := sourceDims.back? | Macro.throwError "expected a source context"
    let mut slots : List Slot := []
    for b in bs do
      match b with
      | `(bracketedBinderF|($xs:ident* : $ty:term)) =>
        let mode := match ty with
          | `(term| Fin $k:ident) => if k.getId == m.getId then some false else none
          | `(term| Fin $_:term → Fin $k:ident) => if k.getId == m.getId then some true else none
          | _ => none
        if let some vec := mode then
          for x in xs do slots := {name := x.getId, value := x, depth := 0, vector := vec} :: slots
      | _ => Macro.throwErrorAt b "expected explicitly named relation parameters"
    let (value, laws) ← lower m slots 0 body
    let mut terms : Array Term := #[⟨name.raw⟩]
    let named : Array Term := match ruleNames with
      | some xs => xs.getElems.map fun x => ⟨x.raw⟩
      | none => laws
    for law in named do
      if !terms.any (fun t => t.raw == law.raw) then terms := terms.push law
    terms := terms ++ #[← `(term| Source.Formula.neg), ← `(term| Source.Formula.iff),
      ← `(term| Source.Formula.rename), ← `(term| Source.Formula.liftRen),
      ← `(term| Fin.lastCases_last), ← `(term| Fin.lastCases_castSucc)]
    let lemmas ← terms.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
    let proof := Lean.Elab.Tactic.setSimpParams (← `(tactic| simp only)) (lemmas.map (·.raw))
    let declaration ← if visibility.isSome then
      `(command| private def $name:ident {$sourceDims:ident*} $bs:bracketedBinder* : Source.Formula $m := $value)
    else `(command| def $name:ident {$sourceDims:ident*} $bs:bracketedBinder* : Source.Formula $m := $value)
    let naturality ← `(command| derive_rename $[$visibility:sourceDeclVisibility]? $name:ident {$dims:ident*} $bs:bracketedBinder* ($r : Fin $m → Fin $n) by $proof:tactic)
    return mkNullNode #[declaration.raw, naturality.raw]

/-- State naturality next to a matrix whose existing named operators or
coordinate lifts must stay visible to downstream simplification. -/
syntax "source_relation " (sourceDeclVisibility)? ident " {" ident+ "} " bracketedBinder+ &"via" ident
    " := " term " naturality_by " tacticSeq : command

macro_rules
  | `(source_relation $[$visibility:sourceDeclVisibility]? $f:ident {$dims:ident*} $bs:bracketedBinder* via $r:ident :=
      $body:term naturality_by $proof:tacticSeq) => do
    let source := dims.pop
    let some n := dims.back? | Macro.throwError "expected target arity"
    let some m := source.back? | Macro.throwError "expected source arity"
    let matrix ← if visibility.isSome then
      `(command| private def $f {$source:ident*} $bs* : Source.Formula $m := $body)
    else `(command| def $f {$source:ident*} $bs* : Source.Formula $m := $body)
    let law ← `(command| derive_rename $[$visibility:sourceDeclVisibility]? $f:ident {$dims:ident*} $bs* ($r : Fin $m → Fin $n) by $proof:tacticSeq)
    return mkNullNode #[matrix.raw, law.raw]

end PPAC.Migration.SourceFormulaDSL
