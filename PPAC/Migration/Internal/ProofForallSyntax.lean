import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.OriginalTransformExprQuery
import PPAC.Migration.Internal.ProofProjectionExpr
import PPAC.Migration.Internal.AbstractTopFormulaOperation
import PPAC.Migration.Internal.PureProofSubstitutionQueries

/-! 原forall四查询与实际AbstractFreeTop规格；两个后继界均为内部对象见证。 -/
namespace PPAC.Migration.Internal.ProofForallSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)

def formulaQuery : Expr 4 := (ObjectProofNode.forallShape.queries[0]).2
def freeQuery : Expr 4 := (ObjectProofNode.forallShape.queries[1]).2
def predecessorFormulaQuery : Expr 4 := (ObjectProofNode.forallShape.queries[2]).2
def transformQuery : Expr 4 := (ObjectProofNode.forallShape.queries[3]).2

def bundle {m} (w : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query formulaQuery w env).conj ((ProjectionExprQuery.query freeQuery w env).conj
    ((ProjectionExprQuery.query predecessorFormulaQuery w env).conj (OriginalTransformExprQuery.query transformQuery w env)))

source_relation atSuccessor {m l} (w z A B : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, env @ 3, z, B) ∧ RawCodeFieldSyntax.field(w, env @ 2, z, B)
    ∧ ProofSubstitutionProjectionSyntax.atOne(w, env @ 2, env @ 3)
    ∧ SyntaxTopFormulaSyntax.abstracted(w, z, env @ 0, A, B, env @ 3, env @ 1)⟫

source_relation atOneSpecification {m l} (w z A : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪∃ x, successor(x, env @ 0) ∧ atSuccessor(w, z, A, x, env)⟫

derive_rename bundle {m l} (w : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [bundle, Formula.rename, PureSyntaxExprQuery.query_rename, ProjectionExprQuery.query_rename, OriginalTransformExprQuery.query_rename]

theorem intro_atOneSpecification {m} {Γ : Context m} (w z A B : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor B (env 0))) (ha : Derives Γ (atSuccessor w z A B env)) : Derives Γ (atOneSpecification w z A env) := by
  apply Derives.exI B
  simpa only [atOneSpecification, Formula.instantiate, Formula.rename, successor_rename, atSuccessor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

source_relation specification {m l} (w z : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪∃ x, successor(x, z) ∧ atOneSpecification(w, z, x, env)⟫

theorem intro_specification {m} {Γ : Context m} (w z A : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor A z)) (ha : Derives Γ (atOneSpecification w z A env)) : Derives Γ (specification w z env) := by
  apply Derives.exI A
  simpa only [specification, Formula.instantiate, Formula.rename, successor_rename, atOneSpecification_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

end PPAC.Migration.Internal.ProofForallSyntax
