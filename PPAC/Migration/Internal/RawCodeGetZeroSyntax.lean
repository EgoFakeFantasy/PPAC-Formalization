import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.RawCodeGetLaws

/-! 输入零码的全候选输出性质与内部索引归纳矩阵。 -/
namespace PPAC.Migration.Internal.RawCodeGetZeroSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeGetSyntax

source_relation correct {m l} (w z i : Fin m) via ρ := ⟪∀ u, get(w, z, i, u) → empty(u)⟫
def matrix : Formula 3 := correct 0 1 2

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (i : Fin m) :
    MinimalPredicates.pred matrix ρ i = correct (ρ 0) (ρ 1) i := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, correct_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem at_value {m} {Γ : Context m} (w z i y : Fin m) (hc : Derives Γ (correct w z i))
    (hy : Derives Γ (get w z i y)) : Derives Γ (empty y) := by
  have hp : Derives Γ ((get w z i y).imp (empty y)) := by
    simpa only [correct, Formula.instantiate, Formula.rename, get_rename, empty_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE y hc
  exact .impE hp hy

end PPAC.Migration.Internal.RawCodeGetZeroSyntax
