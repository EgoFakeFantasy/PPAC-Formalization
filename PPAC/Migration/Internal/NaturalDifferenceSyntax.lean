import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalOrderBasic

/-! 差分见证显式限制在内部ω；唯一性也保留此范围。 -/
namespace PPAC.Migration.Internal.NaturalDifferenceSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax NaturalAdditionSyntax
open NaturalAdditionBounds (below below_rename)

source_relation witness {m k} (w a b d : Fin m) via r := ⟪d ∈ w ∧ sum(w, a, d, b)⟫
source_relation existsDifference {m k} (w a b : Fin m) via r := ⟪∃ x, witness(w, a, b, x)⟫
source_relation positiveWitness {m k} (w a b d : Fin m) via r :=
  ((Formula.mem d w).conj (empty d).neg).conj (sum w a d b)
  naturality_by simp only [positiveWitness, Formula.rename, Formula.neg, empty_rename, sum_rename]
source_relation positiveExists {m k} (w a b : Fin m) via r := ⟪∃ x, positiveWitness(w, a, b, x)⟫
source_relation property {m k} (w a b : Fin m) via r := ⟪below(a, b) → existsDifference(w, a, b)⟫
def matrix : Formula 3 := property 0 1 2

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_difference {m} {Γ : Context m} (w a b d : Fin m) (hd : Derives Γ (.mem d w))
    (hs : Derives Γ (sum w a d b)) : Derives Γ (existsDifference w a b) := by
  have h : Derives Γ (witness w a b d) := .conjI hd hs
  supply_objects [d] by_matrix [witness_rename] using h

theorem intro_positive {m} {Γ : Context m} (w a b d : Fin m) (hd : Derives Γ (.mem d w))
    (hn : Derives Γ (empty d).neg) (hs : Derives Γ (sum w a d b)) : Derives Γ (positiveExists w a b) := by
  have h : Derives Γ (positiveWitness w a b d) := .conjI (.conjI hd hn) hs
  supply_objects [d] by_matrix [positiveWitness_rename] using h

object_subst_rule target_subst for existsDifference () [w a b] along b => c using he hb
end PPAC.Migration.Internal.NaturalDifferenceSyntax
