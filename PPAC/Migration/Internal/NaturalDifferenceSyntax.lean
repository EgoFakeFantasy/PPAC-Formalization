import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalOrderBasic

/-! 差分见证显式限制在内部ω；唯一性也保留此范围。 -/
namespace PPAC.Migration.Internal.NaturalDifferenceSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax NaturalAdditionSyntax
open NaturalAdditionBounds (below below_rename)

source_relation witness {m k} (w a b d : Fin m) via r := ⟪d ∈ w ∧ sum(w, a, d, b)⟫
source_relation existsDifference {m k} (w a b : Fin m) via r := ⟪∃ x, witness(w, a, b, x)⟫
def positiveWitness {m} (w a b d : Fin m) : Formula m :=
  ((Formula.mem d w).conj (empty d).neg).conj (sum w a d b)
def positiveExists {m} (w a b : Fin m) : Formula m := .ex (positiveWitness w.castSucc a.castSucc b.castSucc (Fin.last m))
source_relation property {m k} (w a b : Fin m) via r := ⟪below(a, b) → existsDifference(w, a, b)⟫
def matrix : Formula 3 := property 0 1 2

derive_rename positiveWitness {m k} (w a b d) with r using [Formula.rename, Formula.neg, empty_rename, sum_rename]
derive_rename positiveExists {m k} (w a b) with r using
  [Formula.rename, positiveWitness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_difference {m} {Γ : Context m} (w a b d : Fin m) (hd : Derives Γ (.mem d w))
    (hs : Derives Γ (sum w a d b)) : Derives Γ (existsDifference w a b) := by
  have h : Derives Γ (witness w a b d) := .conjI hd hs
  apply Derives.exI d
  simpa only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h

theorem intro_positive {m} {Γ : Context m} (w a b d : Fin m) (hd : Derives Γ (.mem d w))
    (hn : Derives Γ (empty d).neg) (hs : Derives Γ (sum w a d b)) : Derives Γ (positiveExists w a b) := by
  have h : Derives Γ (positiveWitness w a b d) := .conjI (.conjI hd hn) hs
  apply Derives.exI d
  simpa only [Formula.instantiate, positiveWitness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h

theorem target_subst {m} {Γ : Context m} (w a b c : Fin m) (he : Derives Γ (.equal b c))
    (hb : Derives Γ (existsDifference w a b)) : Derives Γ (existsDifference w a c) := by
  have hi : Derives Γ ((existsDifference w.castSucc a.castSucc (Fin.last m)).instantiate b) := by
    simpa only [Formula.instantiate, existsDifference_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hb
  have ho := Derives.eqSubst (existsDifference w.castSucc a.castSucc (Fin.last m)) he hi
  simpa only [Formula.instantiate, existsDifference_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.NaturalDifferenceSyntax
