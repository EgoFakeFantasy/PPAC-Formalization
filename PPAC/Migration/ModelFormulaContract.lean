import Lean

/-! Closure and interpretation of Project formulas whose arguments are bound variables.
The formula, its interpretation and both proof terms are supplied by the calling module.
Like the pinned `derive_free_closed`, the closure certificate has the constructor's binders.
The existing PPAC certificates here are ordinary theorems with no simp attribute. -/
namespace PPAC.Migration
open Lean Elab Command

syntax (name := modelFormulaContract)
  "model_formula_contract " ident "{" ident "}" "(" ident+ ")" " ↔ " term
  " closed_by " term " semantics_by " term : command

elab_rules : command
  | `(model_formula_contract $f:ident {$arity:ident} ($xs:ident*) ↔ $predicate:term
        closed_by $closedProof:term semantics_by $semProof:term) => do
    let closedName := mkIdentFrom f (f.getId.appendAfter "_freeClosed")
    let semName := mkIdentFrom f (f.getId.appendAfter "_semantics")
    let model := mkIdent `M
    let hModel := mkIdent `hM
    let env := mkIdent `env
    let theoryModels := mkIdent `YesMetaZFC.Logic.FirstOrder.Theory.Models
    let nativeZF := mkIdent `PPAC.Migration.nativeZF
    let envType := mkIdent `YesMetaZFC.SetTheory.Env
    let reduct := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
    let satisfies := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
    let binders ← xs.mapM fun x => `(bracketedBinder| ($x : Fin $arity))
    let args : Array Term := xs.map fun x => ⟨x.raw⟩
    let values ← xs.mapM fun x => `(($env).bound $x)
    let formula ← `($f $args*)
    elabCommand (← `(theorem $closedName:ident {$arity:ident : Nat} $binders* :
      ($formula).FreeClosed := $closedProof))
    elabCommand (← `(theorem $semName:ident ($hModel:ident : $theoryModels $model $nativeZF)
      {$arity:ident : Nat} ($env:ident : $envType ($reduct $model) $arity) $binders* :
      $satisfies $env $formula ↔ $predicate $values* := $semProof))

/-- Build the two certificates by unfolding the constructors of the Project formula and applying
the listed interpretations to its children. The syntax tree and semantic predicate stay explicit. -/
syntax (name := interpretedProjectFormula)
  "interpret_project_formula " ident "{" ident "}" "(" ident+ ")" " ↔ " term
  " closed_with " "[" term,* "]" " interpreted_with " "[" term,* "]" : command

elab_rules : command
  | `(interpret_project_formula $f:ident {$arity:ident} ($xs:ident*) ↔ $predicate:term
        closed_with [$cs:term,*] interpreted_with [$ss:term,*]) => do
    let head ← match predicate with
      | `($name:ident) => pure name
      | `($name:ident $arg:ident) => pure name
      | _ => throwErrorAt predicate "expected a predicate name or a predicate applied to the model hypothesis"
    let constTerm (n : Name) : Term := ⟨(mkIdent n).raw⟩
    let closedLemmas := #[⟨f.raw⟩, constTerm `YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed] ++ cs.getElems
    let structural := #[`satisfies_conj_iff, `satisfies_disj_iff, `satisfies_imp_iff, `satisfies_neg_iff,
      `satisfies_forall_iff, `satisfies_exists_iff, `satisfies_mem_iff]
    let semLemmas := #[⟨f.raw⟩, ⟨head.raw⟩] ++
      structural.map (fun n => constTerm (`YesMetaZFC.SetTheory.Definitional.Project.Formula ++ n)) ++
      #[constTerm `YesMetaZFC.SetTheory.Definitional.Project.Term.eval_bound] ++ ss.getElems
    let closedArgs ← closedLemmas.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
    let semArgs ← semLemmas.mapM fun t => `(Parser.Tactic.simpLemma| $t:term)
    let closedTac := Lean.Elab.Tactic.setSimpParams (← `(tactic| simp -implicitDefEqProofs)) (closedArgs.map (·.raw))
    let semTac := Lean.Elab.Tactic.setSimpParams (← `(tactic| simp only)) (semArgs.map (·.raw))
    let closedProof ← `(by $closedTac:tactic)
    let semProof ← `(by $semTac:tactic <;> rfl)
    elabCommand (← `(model_formula_contract $f:ident {$arity:ident} ($xs:ident*) ↔ $predicate:term
      closed_by $closedProof:term semantics_by $semProof:term))

end PPAC.Migration

/-! Declarations for a Project matrix and its closure proof, and for the
interpretation of a source relation on a model assignment. All resulting
theorems keep the ordinary formula and predicate heads. -/
namespace PPAC.Migration.ModelFormulaDeclarations
open Lean Parser.Term

macro "model_formula " f:ident bs:bracketedBinder* " : " ty:term " := " body:term
    " closed_by " proof:term : command => do
  let mut args : Array Term := #[]
  for b in bs do
    match b with
    | `(bracketedBinderF| {$xs:ident* $[: $_]?}) => pure ()
    | `(bracketedBinderF| ($xs:ident* : $_)) =>
      for x in xs do args := args.push x
    | _ => Macro.throwErrorAt b "expected named parameters of the matrix"
  let closed := mkIdentFrom f (f.getId.appendAfter "_freeClosed")
  let matrix ← `(command| def $f $bs* : $ty := $body)
  let law ← `(command| theorem $closed $bs* : ($f $args*).FreeClosed := $proof)
  return ⟨mkNullNode #[matrix.raw, law.raw]⟩

/-- Scalar slots are interpreted by the given environment. A vector of slots
is interpreted pointwise; a formula or operation parameter is unchanged. -/
macro "source_readback " thm:ident bs:bracketedBinder* f:ident &"as_relation" pred:ident
    &"in_model" model:ident &"at_env" env:ident &"on" "[" xs:ident,* "]" " := " proof:term : command => do
  let mut dim : Option Name := none
  for b in bs do
    match b with
    | `(bracketedBinderF| ($ns:ident* : Fin $m:ident → $_)) =>
      if ns.any (fun n => n.getId == env.getId) then dim := some m.getId
    | _ => pure ()
  let some arity := dim | Macro.throwErrorAt env "expected an assignment on Fin m"
  let mut values : Array Term := #[]
  for x in xs.getElems do
    let mut value : Term := x
    for b in bs do
      match b with
      | `(bracketedBinderF| ($ns:ident* : $ty:term)) =>
        if ns.any (fun n => n.getId == x.getId) then
          match ty with
          | `(term| Fin $m:ident) =>
            if m.getId == arity then value ← `(term| $env $x)
          | `(term| Fin $_:term → Fin $m:ident) =>
            if m.getId == arity then value ← `(term| fun i => $env ($x i))
          | _ => pure ()
      | _ => pure ()
    values := values.push value
  let args := xs.getElems
  let realizes := mkIdent `PPAC.Migration.Source.Formula.Realize
  let reduct := mkIdent `YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
  `(theorem $thm $bs* :
      $realizes ($reduct $model).mem
        $env ($f $args*) ↔ $pred $values* := $proof)

end PPAC.Migration.ModelFormulaDeclarations
