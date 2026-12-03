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
