import PPAC.Migration.Internal.RawCodeShiftSyntax
import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListIterationTransport

/-! 两条真实投影轨迹在同一内部自然索引上的步关系；归纳矩阵仅为纯对象公式。 -/
namespace PPAC.Migration.Internal.StructuralListShiftSyntax
open Source SourceAlgebra SourceLogic StructuralListProjectionSyntax

source_relation coupled {m k} (head : Bool) (w a b r : Fin m) via s :=
  ⟪∀ u u1, iteration(head, w, a, r, u) → iteration(head, w, b, r, u1) → step(head, w, u, u1)⟫

def matrix (head : Bool) : Formula 4 := coupled head 0 1 2 3

theorem matrix_pred {m} (head : Bool) (ρ : Fin 3 → Fin m) (x : Fin m) :
    MinimalPredicates.pred (matrix head) ρ x = coupled head (ρ 0) (ρ 1) (ρ 2) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, coupled_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

use_formula_proofs RawCodeShiftSyntax.at_values []
end PPAC.Migration.Internal.StructuralListShiftSyntax
