import Lean

/-! State a formula's naturality under renaming its coordinates.
Keep the original telescope and proof: scalar coordinates move through the
given map, coordinate families move pointwise, and parameters stay fixed. -/
namespace PPAC.Migration.Renaming
open Lean Parser.Term

declare_syntax_cat sourceRenamedArgument
syntax ident " := " term : sourceRenamedArgument
declare_syntax_cat sourceDeclVisibility
syntax &"private" : sourceDeclVisibility

syntax (name := deriveRename) "derive_rename " (sourceDeclVisibility)? ident bracketedBinder+
    (&"as_law" ident)? (&"reindex" "[" sourceRenamedArgument,* "]")? " by " tacticSeq : command

macro_rules
  | `(derive_rename $[$visibility:sourceDeclVisibility]? $f:ident $binders:bracketedBinder*
      $[as_law $alias:ident]? $[reindex [$overrides:sourceRenamedArgument,*]]? by $pr:tacticSeq) => do
    let mut chosen : List (Name × Term) := []
    if let some args := overrides then
      for arg in args.getElems do
        match arg with
        | `(sourceRenamedArgument| $key:ident := $value:term) => chosen := (key.getId, value) :: chosen
        | _ => Macro.throwUnsupported
    let some last := binders.back? | Macro.throwError "expected a final renaming map"
    let (r, source) ← match last with
      | `(bracketedBinderF|($r:ident : Fin $m:ident → Fin $_:ident)) => pure (r, m)
      | _ => Macro.throwErrorAt last "the final binder must be a map between two finite contexts"
    let mut before : Array Term := #[]
    let mut after : Array Term := #[]
    for b in binders.pop do
      match b with
      | `(bracketedBinderF|{$xs:ident* $[: $_]?}) => pure ()
      | `(bracketedBinderF|($xs:ident* : $ty:term)) =>
        for x in xs do
          before := before.push x
          let newArg : Term ← match ty with
            | `(term| Fin $m:ident) =>
              if m.getId == source.getId then `(term| ($r $x)) else pure x
            | `(term| Fin $_:term → Fin $m:ident) =>
              if m.getId == source.getId then `(term| (fun i => $r ($x i))) else pure x
            | _ => pure x
          after := after.push (((chosen.find? fun entry => entry.1 == x.getId).map Prod.snd).getD newArg)
      | _ => Macro.throwErrorAt b "expected parameters or a named group of arguments"
    let result := alias.getD (mkIdentFrom f (f.getId.appendAfter "_rename"))
    let equation ← `(term| ($f $before*).rename $r = $f $after*)
    if visibility.isSome then
      `(command| private theorem $result:ident $binders:bracketedBinder* : $equation := by $pr:tacticSeq)
    else
      `(command| theorem $result:ident $binders:bracketedBinder* : $equation := by $pr:tacticSeq)

/-- Common case: a relation depends only on scalar coordinates.
The list after `using` contains its previously established component lemmas. -/
macro "derive_rename " f:ident " {" m:ident n:ident "} " "(" xs:ident+ ")"
    " with " r:ident " using " "[" rules:term,* "]" : command => do
  let terms : Array Term := #[⟨f.raw⟩] ++ rules.getElems
  let lemmas ← terms.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
  let proof := Lean.Elab.Tactic.setSimpParams (← `(tactic| simp only)) (lemmas.map (·.raw))
  `(derive_rename $f:ident {$m $n} ($xs* : Fin $m) ($r : Fin $m → Fin $n) by $proof:tactic)

end PPAC.Migration.Renaming
