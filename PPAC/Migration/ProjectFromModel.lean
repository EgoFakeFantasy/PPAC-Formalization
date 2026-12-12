import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.SourceSyntax

/-! Reconstruct a Project formula from a model predicate. Named definitions stay atomic;
only the logical constructors and their binders are traversed. The caller may specify
a different object relation and argument order for an atom. -/
namespace PPAC.Migration
open Lean Meta Elab Term

declare_syntax_cat projectAtomRule
syntax ident " ↦ " term : projectAtomRule
syntax (name := modelArgs) "model_args% " ident : term
syntax (name := modelCoord) "coord[" num "]" : term
syntax (name := reifyModelFormula)
  "project_from " ident "{" ident "}" "(" ident+ ")" " atom_rules " "[" projectAtomRule,* "]" : term

syntax "source_from " ident "{" ident "}" "(" ident+ ")" : term

private inductive Coord where
  | parameter (stx : Term)
  | boundAt (depth : Nat)
private structure ProjectScope where
  arity : Term
  source : Bool := false
  depth : Nat := 0
  coords : Array (FVarId × Coord) := #[]

private def coordinate? (scope : ProjectScope) (arg : Expr) : TermElabM (Option Term) := do
  if arg.isFVar then
    let some (_, c) := scope.coords.find? (fun (id, _) => id == arg.fvarId!) | return none
    match c with
    | .parameter t =>
      let mut t := t
      for _ in [:scope.depth] do
        t ← if scope.source then `(Fin.castSucc $t) else `(Fin.succ $t)
      return some t
    | .boundAt level =>
      if scope.source then
        let offset : Term := ⟨Syntax.mkNumLit (toString (level - 1))⟩
        let mut t ← `(Fin.last ($(scope.arity) + $offset))
        for _ in [:scope.depth - level] do t ← `(Fin.castSucc $t)
        return some t
      let i : Term := ⟨Syntax.mkNumLit (toString (scope.depth - level))⟩
      let d : Term := ⟨Syntax.mkNumLit (toString scope.depth)⟩
      return some (← `(($i : Fin ($(scope.arity) + $d))))
  if arg.isAppOfArity ``OfNat.ofNat 3 then
    if let .lit (.natVal n) := arg.getAppArgs[1]! then
      return some ⟨Syntax.mkNumLit (toString n)⟩
  if let .lit (.natVal n) := arg then return some ⟨Syntax.mkNumLit (toString n)⟩
  return none

private def applyCoordinates (scope : ProjectScope) (args : Array Expr) (id : Ident) : TermElabM Term := do
  let mut coords : Array Term := #[]
  for a in args do
    if let some c ← coordinate? scope a then coords := coords.push c
  `(($id $coords*))

private partial def fillAtom (scope : ProjectScope) (args : Array Expr) (s : Syntax) :
    TermElabM Syntax := do
  if let `(model_args% $f:ident) := s then return (← applyCoordinates scope args f).raw
  if let `(coord[$position:num]) := s then
    let i := position.getNat
    unless i < args.size do throwErrorAt s "atomic argument index out of range"
    let some t ← coordinate? scope args[args.size - 1 - i]! |
      throwErrorAt s "the specified atomic argument is not a formula coordinate or numeral"
    return t.raw
  match s with
  | .node info k children => return .node info k (← children.mapM (fillAtom scope args))
  | _ => return s

private def atomHead? (env : Environment) (f : Expr) : Option Name :=
  match f with
  | .const n _ => some n
  | .proj n i _ => (getStructureFields env n)[i]?.map (n ++ ·)
  | _ => none

private def projectPrimitive? (name : Name) : TermElabM (Option Term) := do
  -- These constructors are supplied by the importing construction module.
  let enc := mkIdent `PPAC.Migration.ProjectSyntax.encode
  match name with
  | `Ne =>
    let eq := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalEq
    return some (← `((.neg ($eq (.bound coord[1]) (.bound coord[0])))))
  | `PPAC.Migration.ForcingSupportSize.Injection =>
    let atom := mkIdent `PPAC.Migration.Source.SetLanguage.injection
    return some (← `(($enc id ($atom coord[0] coord[2] coord[1]))))
  | `PPAC.Migration.ForcingSupportSize.MapsTo =>
    let atom := mkIdent `PPAC.Migration.Source.SetLanguage.mapsTo
    return some (← `(($enc id ($atom coord[0] coord[2] coord[1]))))
  | `PPAC.Migration.ForcingConditionGraphs.FunctionOn =>
    let atom := mkIdent `PPAC.Migration.Source.SetLanguage.functionOn
    return some (← `(($enc id ($atom coord[0] coord[1]))))
  | `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.Code =>
    let code := mkIdent `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowskiProject.code
    return some (← `(($code (.bound coord[2]) (.bound coord[1]) (.bound coord[0]))))
  | _ => return none

private def sourceAtom (scope : ProjectScope) (args : Array Expr) (name : Name) : TermElabM Term := do
  let special (n : Name) (order : Array Nat) : TermElabM Term := do
    let xs ← order.mapM fun i => do
      unless i < args.size do throwError "source atom has too few arguments"
      let some x ← coordinate? scope args[args.size - 1 - i]! |
        throwError "source atom expected a bound or free coordinate"
      return x
    let head := mkIdent n
    `(($head $xs*))
  match name with
  | `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.Code =>
    special `PPAC.Migration.PairSyntax.ordered #[2, 1, 0]
  | `PPAC.Migration.ForcingSupportSize.Injection =>
    special `PPAC.Migration.Source.SetLanguage.injection #[0, 2, 1]
  | `PPAC.Migration.ForcingSupportSize.MapsTo =>
    special `PPAC.Migration.Source.SetLanguage.mapsTo #[0, 2, 1]
  | `PPAC.Migration.ForcingConditionGraphs.FunctionOn =>
    special `PPAC.Migration.Source.SetLanguage.functionOn #[0, 1]
  | _ =>
    match name.getString! with
    | "mem" => special `PPAC.Migration.Source.Formula.mem #[1, 0]
    | "Eq" => special `PPAC.Migration.Source.Formula.equal #[1, 0]
    | "PairMember" => special `PPAC.Migration.Source.SetLanguage.edge #[0, 2, 1]
    | _ =>
      let candidate := name.getPrefix.str name.getString!.decapitalize
      unless (← getEnv).contains candidate do throwError "no source relation for {name}"
      applyCoordinates scope args (mkIdent candidate)

private partial def compileModel (scope : ProjectScope) (rules : Array (Name × Syntax))
    (e : Expr) : TermElabM Term := do
  let e := e.consumeMData
  let next := compileModel scope rules
  let args := e.getAppArgs
  if e.isAppOfArity ``And 2 then return ← `((.conj $(← next args[0]!) $(← next args[1]!)))
  if e.isAppOfArity ``Or 2 then return ← `((.disj $(← next args[0]!) $(← next args[1]!)))
  if e.isAppOfArity ``Iff 2 then
    return ← `((.iff $(← next args[0]!) $(← next args[1]!)))
  if e.isAppOfArity ``Not 1 then return ← `((.neg $(← next args[0]!)))
  let underBinder (name : Name) (type body : Expr) := withLocalDeclD name type fun x => do
    let depth := scope.depth + 1
    compileModel { scope with depth, coords := scope.coords.push (x.fvarId!, .boundAt depth) }
      rules (body.instantiate1 x)
  if e.isAppOfArity ``Exists 2 then
    let .lam name type body _ := args[1]!.consumeMData | throwError "expected an existential binder"
    let matrix ← underBinder name type body
    return ← if scope.source then `((.ex $matrix)) else `((.existsE $matrix))
  if let .forallE name type body _ := e then
    if ← isProp type then
      return ← withLocalDeclD name type fun h => do
        `((.imp $(← next type) $(← next (body.instantiate1 h))))
    let matrix ← underBinder name type body
    return ← if scope.source then `((.all $matrix)) else `((.forallE $matrix))
  let some name := atomHead? (← getEnv) e.getAppFn | throwError "unrecognized model atom {e}"
  for (key, template) in rules do
    if key == name || key == name.getString!.toName then
      return ⟨← fillAtom scope args template⟩
  if scope.source then return ← sourceAtom scope args name
  if let some primitive ← projectPrimitive? name then return ⟨← fillAtom scope args primitive.raw⟩
  let cname := name.getString!
  let primitive? : Option Term ← match cname with
    | "PairMember" => do
      let enc := mkIdent `PPAC.Migration.ProjectSyntax.encode
      let edge := mkIdent `PPAC.Migration.Source.SetLanguage.edge
      pure (some (← `(($enc id ($edge coord[0] coord[2] coord[1])))))
    | "mem" => do pure (some (← `((.mem (.bound coord[1]) (.bound coord[0])))))
    | "Eq" => do
      let eq := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalEq
      pure (some (← `(($eq (.bound coord[1]) (.bound coord[0])))))
    | "SuccessorOf" => do
      let succ := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula.isSuccessor
      pure (some (← `(($succ (.bound coord[1]) (.bound coord[0])))))
    | _ => pure none
  if let some primitive := primitive? then return ⟨← fillAtom scope args primitive.raw⟩
  let .str p s := name | throwError "unsupported atomic predicate {name}"
  let candidate := Name.str p s.decapitalize
  unless (← getEnv).contains candidate do throwError "no Project formula registered for {name}"
  let result ← applyCoordinates scope args (mkIdent candidate)
  if (← getConstInfo candidate).type.getForallBody.isAppOf `PPAC.Migration.Source.Formula then
    let enc := mkIdent `PPAC.Migration.ProjectSyntax.encode
    return ← `(($enc id $result))
  return result

private def reifyModel (source : Bool) (name : Name) (value : Expr) (arity : Ident) (xs : Array Ident)
    (rules : Array (Name × Syntax)) : TermElabM Term :=
  lambdaTelescope value fun params body => do
    let mut scope : ProjectScope := { arity := ⟨arity.raw⟩, source := source }
    for x in xs do
      let mut found := false
      for p in params do
        if (← p.fvarId!.getDecl).userName == x.getId then
          scope := { scope with coords := scope.coords.push (p.fvarId!, .parameter ⟨x.raw⟩) }
          found := true
          break
      unless found do throwErrorAt x "no such coordinate in {name}"
    compileModel scope rules body

elab_rules : term
  | `(project_from $pred:ident {$arity:ident} ($xs:ident*) atom_rules [$maps:projectAtomRule,*]) => do
    let name ← realizeGlobalConstNoOverloadWithInfo pred
    let some value := (← getConstInfo name).value? | throwErrorAt pred "expected a predicate definition"
    let rules ← maps.getElems.mapM fun item => do
      let `(projectAtomRule| $k:ident ↦ $out:term) := item | throwUnsupportedSyntax
      return (k.getId, out.raw)
    let syntaxTree ← reifyModel false name value arity xs rules
    let formula := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula
    elabTerm (← `(($syntaxTree : $formula 1 $arity))) none

  | `(source_from $pred:ident {$arity:ident} ($xs:ident*)) => do
    let name ← realizeGlobalConstNoOverloadWithInfo pred
    let some value := (← getConstInfo name).value? | throwErrorAt pred "expected a predicate definition"
    let syntaxTree ← reifyModel true name value arity xs #[]
    elabTerm (← `(($syntaxTree : Source.Formula $arity))) none

/-! Interpretation certificates consume exactly the closure and model lemmas named by each
child. An explicit one-sided rule records a primitive which contributes only one certificate. -/
declare_syntax_cat projectHint
syntax ident (num)? : projectHint
syntax "project_source_rule " ident : projectHint
syntax "project_shape_rule " ident : projectHint
syntax "closure_rule " term : projectHint
syntax "interpretation_rule " term : projectHint
syntax "certify_project_model " ident "{" ident "}" "(" ident+ ")" " ↔ " term
  " using " "[" projectHint,* "]" : command
syntax "project_model " ident "{" ident "}" "(" ident+ ")" " ↔ " term
  " atom_rules " "[" projectAtomRule,* "]" " using " "[" projectHint,* "]" : command

open Lean.Elab.Command in
private def expandProjectHints (hs : Array (TSyntax `projectHint)) :
    CommandElabM (Array Term × Array Term) := do
  let mut cs := #[]
  let mut ss := #[]
  let hM := mkIdent `hM
  let M := mkIdent `M
  let modelExt := mkIdent `ModelTransfer.extensionality
  let idTerm (n : Name) : Term := ⟨(mkIdent n).raw⟩
  -- simp treats a bare definition name as an unfolding rule.
  let simpTerm (t : Term) : Term :=
    match t with
    | `(term| ($n:ident)) => ⟨n.raw⟩
    | _ => t
  for h in hs do
    match h with
    | `(projectHint| closure_rule $t:term) => cs := cs.push (simpTerm t)
    | `(projectHint| interpretation_rule $t:term) => ss := ss.push (simpTerm t)
    | `(projectHint| project_source_rule $n:ident) =>
      let sem := mkIdentFrom n (n.getId.appendAfter "_semantics")
      ss := ss.push (← `($sem ($M:ident := $M:term)))
    | `(projectHint| project_shape_rule $n:ident) =>
      let p := `YesMetaZFC.SetTheory.Definitional.Project.Formula
      cs := cs.push (idTerm (p ++ n.getId))
      ss := ss.push (idTerm (p ++ Name.mkSimple ("satisfies_" ++ n.getId.toString ++ "_iff")))
    | `(projectHint| $n:ident $[$i:num]?) =>
      match n.getId.toString with
      | "source_encoding" =>
        cs := cs.push (idTerm `ProjectSyntax.freeClosed)
        let encode := mkIdent `GodelDefRecursion.encode_semantics
        ss := ss.push (← `($encode ($modelExt $hM)))
      | "source_edge" => ss := ss.push (idTerm `KuratowskiZF.source_edge)
      | "object_iff" =>
        ss := ss.push (idTerm `YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_iff_iff)
      | "extensional_eq" =>
        cs := cs.push (idTerm `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalEq)
        let eq := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies_extensionalEq_iff_eq
        ss := ss.push (← `($eq ($modelExt $hM)))
      | "kuratowski_code" =>
        cs := cs.push (idTerm `PureKuratowskiProject.code)
        let correct := mkIdent `KuratowskiZF.code_correct
        ss := ss.push (← `($correct $hM))
      | _ =>
        cs := cs.push (idTerm (n.getId.appendAfter "_freeClosed"))
        let sem := mkIdentFrom n (n.getId.appendAfter "_semantics")
        match i with
        | some i => ss := ss.push (← `($sem $hM $i))
        | none => ss := ss.push (← `($sem $hM))
    | _ => throwUnsupportedSyntax
  return (cs, ss)

open Lean.Elab.Command in
elab_rules : command
  | `(certify_project_model $f:ident {$arity:ident} ($xs:ident*) ↔ $pred:term using [$hs:projectHint,*]) => do
    let (cs, ss) ← expandProjectHints hs.getElems
    elabCommand (← `(interpret_project_formula $f {$arity} ($xs*) ↔ $pred
      closed_with [$cs,*] interpreted_with [$ss,*]))

open Lean.Elab.Command in
elab_rules : command
  | `(project_model $f:ident {$arity:ident} ($xs:ident*) ↔ $pred:term
       atom_rules [$rules:projectAtomRule,*] using [$hs:projectHint,*]) => do
    let head ← match pred with
      | `($p:ident) => pure p
      | `($p:ident $_:ident) => pure p
      | _ => throwErrorAt pred "expected a named model predicate"
    let binders ← xs.mapM fun x => `(bracketedBinder| ($x : Fin $arity))
    let form := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula
    elabCommand (← `(def $f {$arity : Nat} $binders* : $form 1 $arity :=
      project_from $head {$arity} ($xs*) atom_rules [$rules,*]))
    elabCommand (← `(certify_project_model $f {$arity} ($xs*) ↔ $pred using [$hs,*]))

/-! Read the atomic children of a Project formula without unfolding their definitions.
The existing explicit certificate forms remain available for formulas whose intended
rewrite order, specialized semantic lemma or choice of closure rule is different. -/
private inductive ProjectChild where
  | standard (name : Name)
  | source (name : Name)
  | shape (name : Name)
  deriving BEq, Inhabited

private partial def formulaChildren (env : Environment) (e : Expr)
    (acc : Array ProjectChild := #[]) : Except String (Array ProjectChild) := do
  let add (a : Array ProjectChild) (h : ProjectChild) := if a.contains h then a else a.push h
  let e := e.consumeMData
  if let .lam _ _ b _ := e then return ← formulaChildren env b acc
  let some n := e.getAppFn.constName? | throw "expected a named Project formula constructor"
  let args := e.getAppArgs
  let last := args.back!
  if n.getPrefix == `YesMetaZFC.SetTheory.Definitional.Formula then
    match n.getString! with
    | "iff" | "conj" | "disj" | "imp" =>
      let acc := if n.getString! == "iff" then add acc (.standard `object_iff) else acc
      return ← formulaChildren env last (← formulaChildren env args[args.size - 2]! acc)
    | "existsE" | "forallE" | "neg" => return ← formulaChildren env last acc
    | "mem" | "falsum" | "truth" => return acc
    | _ => throw s!"unsupported Project constructor {n}"
  if n == `PPAC.Migration.ProjectSyntax.encode then
    let acc := add acc (.standard `source_encoding)
    let some q := last.getAppFn.constName? | throw "expected a named encoded source formula"
    if q == `PPAC.Migration.Source.SetLanguage.edge then return add acc (.standard `source_edge)
    let q := match q with
      | `PPAC.Migration.Source.SetLanguage.mapsTo => `PPAC.Migration.ForcingSupportSize.mapsTo
      | `PPAC.Migration.Source.SetLanguage.injection => `PPAC.Migration.ForcingSupportSize.injection
      | `PPAC.Migration.Source.SetLanguage.functionOn => `PPAC.Migration.ForcingConditionGraphs.functionOn
      | _ => q
    unless env.contains (q.appendAfter "_semantics") do throw s!"no source interpretation for {q}"
    return add acc (.source q)
  if n == `YesMetaZFC.SetTheory.Definitional.Project.Formula.extensionalEq then
    return add acc (.standard `extensional_eq)
  if n.getString! == "code" && n.getPrefix.getString! == "PureKuratowskiProject" then
    return add acc (.standard `kuratowski_code)
  if n.getPrefix == `YesMetaZFC.SetTheory.Definitional.Project.Formula then
    return add acc (.shape (Name.mkSimple n.getString!))
  unless env.contains (n.appendAfter "_freeClosed") && env.contains (n.appendAfter "_semantics") do
    throw s!"no paired closure and interpretation for {n}"
  return add acc (.standard n)

syntax "infer_project_contract " ident "{" ident "}" "(" ident+ ")" " ↔ " term : command
open Lean.Elab.Command in
elab_rules : command
  | `(infer_project_contract $f:ident {$arity:ident} ($xs:ident*) ↔ $pred:term) => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
    let some value := (← getConstInfo n).value? | throwErrorAt f "expected a Project formula definition"
    let .ok children := formulaChildren (← getEnv) value | throwErrorAt f "explicit certificate hints required"
    let hints ← children.mapM fun k => do
      match k with
      | .standard name => `(projectHint| $(mkIdent name):ident)
      | .shape name => `(projectHint| project_shape_rule $(mkIdent name):ident)
      | .source name => `(projectHint| project_source_rule $(mkIdent name):ident)
    elabCommand (← `(certify_project_model $f {$arity} ($xs*) ↔ $pred using [$hints,*]))

/-- Define the Project formula and infer its two public contracts from its atomic children. -/
syntax "infer_project_model " ident "{" ident "}" "(" ident+ ")" " ↔ " term
  (" atom_rules " "[" projectAtomRule,* "]")? : command
open Lean.Elab.Command in
elab_rules : command
  | `(infer_project_model $f:ident {$arity:ident} ($xs:ident*) ↔ $pred:term
       $[atom_rules [$rules:projectAtomRule,*]]?) => do
    let head ← match pred with
      | `($p:ident) => pure p
      | `($p:ident $_:ident) => pure p
      | _ => throwErrorAt pred "expected a named model predicate"
    let binders ← xs.mapM fun x => `(bracketedBinder| ($x : Fin $arity))
    let form := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula
    let atoms := rules.map (·.getElems) |>.getD #[]
    elabCommand (← `(def $f {$arity : Nat} $binders* : $form 1 $arity :=
      project_from $head {$arity} ($xs*) atom_rules [$atoms,*]))
    elabCommand (← `(infer_project_contract $f {$arity} ($xs*) ↔ $pred))

/-- The default reification has no overrides for atomic relation symbols. -/
macro "project_model " f:ident "{" arity:ident "}" "(" xs:ident+ ")" " ↔ " pred:term
    " using " "[" hs:projectHint,* "]" : command =>
  `(project_model $f {$arity} ($xs*) ↔ $pred atom_rules [] using [$hs,*])

/-- A source biconditional realizes as two object implications. -/
private theorem interpretedIff {P Q : Prop} : ((P → Q) ∧ (Q → P)) ↔ (P ↔ Q) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Reify the predicate with last-slot source binders and read that same matrix
back through the given interpretation of its atomic relations. -/
syntax "source_model " ident "{" ident "}" "(" ident+ ")" " ↔ " ident
    &"in_model" ident &"at_env" ident " using " "[" term,* "]" : command

macro_rules
  | `(source_model $f:ident {$m:ident} ($xs:ident*) ↔ $pred:ident
       in_model $model:ident at_env $env:ident using [$hs:term,*]) => do
    let law := mkIdentFrom f (f.getId.appendAfter "_semantics")
    let matrix ← `(command| def $f {$m : Nat} ($xs:ident* : Fin $m) : Source.Formula $m :=
      source_from $pred {$m} ($xs*))
    let structural : Array Term := #[⟨f.raw⟩, ⟨pred.raw⟩, ← `(Source.Formula.iff),
      ← `(Source.Formula.Realize), ← `(Nat.add_zero), ← `(Fin.lastCases_last), ← `(Fin.lastCases_castSucc),
      ← `(interpretedIff)]
    let hints ← (structural ++ hs.getElems).mapM fun h => `(Parser.Tactic.simpLemma| $h:term)
    let readTac := Lean.Elab.Tactic.setSimpParams (← `(tactic| simp only)) (hints.map (·.raw))
    let readProof ← `(by $readTac:tactic <;> rfl)
    let meaning ← `(command| source_readback $law:ident {$m : Nat} ($env : Fin $m → ($model).Carrier .set)
        ($xs:ident* : Fin $m) $f:ident as_relation $pred:ident in_model $model:ident at_env $env:ident on [$xs:ident,*] := $readProof)
    return mkNullNode #[matrix.raw, meaning.raw]

end PPAC.Migration
