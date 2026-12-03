import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.RawCodeProjectionBounds
import PPAC.Migration.Internal.RawCodeGetLaws

/-! get值不超过自然种子的全输入／全输出内部索引归纳矩阵；不改变实际执行定义。 -/
namespace PPAC.Migration.Internal.RawCodeGetBoundsSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

source_relation point {m l} (w x i y : Fin m) via ρ :=
  ⟪x ∈ w ∧ RawCodeGetSyntax.get(w, x, i, y) → NaturalAdditionBounds.below(y, x)⟫

source_relation correct {m l} (w i : Fin m) via ρ := ⟪∀ u u1, point(w, u, i, u1)⟫

def matrix : Formula 2 := correct 0 1

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (i : Fin m) : MinimalPredicates.pred matrix ρ i = correct (ρ 0) i := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, correct_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem at_value {m} {Γ : Context m} (w i x y : Fin m) (hc : Derives Γ (correct w i)) : Derives Γ (point w x i y) := by
  have h0 := Derives.allE x hc
  have h1 := Derives.allE y h0
  simpa only [correct, Formula.instantiate, Formula.rename, point_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h1

end PPAC.Migration.Internal.RawCodeGetBoundsSyntax
