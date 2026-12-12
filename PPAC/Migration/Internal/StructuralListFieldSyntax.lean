import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListPositions

/-! 字段值是实际tail求值之后的原head投影；所有中间值保持内部对象见证。 -/
namespace PPAC.Migration.Internal.StructuralListFieldSyntax
open Source SourceAlgebra SourceLogic StructuralListProjectionSyntax

source_relation field {m k} (w n i y : Fin m) via s := ⟪∃ x, iteration(false, w, n, i, x) ∧ step(true, w, x, y)⟫

source_relation existsField {m k} (w n i : Fin m) via s := ⟪∃ x, x ∈ w ∧ field(w, n, i, x)⟫

theorem intro_field {m} {Γ : Context m} (w n i y t : Fin m)
    (ht : Derives Γ (iteration false w n i t)) (hy : Derives Γ (step true w t y)) : Derives Γ (field w n i y) := by
  apply Derives.exI t
  simp only [Formula.instantiate, Formula.rename, iteration_rename, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI ht hy

theorem intro_exists {m} {Γ : Context m} (w n i y : Fin m) (hy : Derives Γ (.mem y w))
    (hf : Derives Γ (field w n i y)) : Derives Γ (existsField w n i) := by
  apply Derives.exI y
  simp only [Formula.instantiate, Formula.rename, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hy hf

object_subst_rule output_subst for field () [w n i y] along y => z using he hy

theorem index_subst {m} {Γ : Context m} (w n i j y : Fin m) (he : Derives Γ (.equal i j))
    (hy : Derives Γ (field w n i y)) : Derives Γ (field w n j y) := by
  subst_object he in hy at_matrix (field w.castSucc n.castSucc (Fin.last m) y.castSucc) via [field_rename]
end PPAC.Migration.Internal.StructuralListFieldSyntax
