import PPAC.Migration.Internal.RawCodeShiftStep
import PPAC.Migration.Internal.StructuralListShiftSyntax

/-! 对象ω移位归纳的零点和后继步；前驱值均由实际内部递归图存在性取得。 -/
namespace PPAC.Migration.Internal.StructuralListShiftStep
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListShiftSyntax StructuralListIterationTransport
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem empty_point {m} {Γ : Context m} (head : Bool) (w a b r u v : Fin m)
    (hr : Derives Γ (empty r)) (hab : Derives Γ (step head w a b))
    (hu : Derives Γ (iteration head w a r u)) (hv : Derives Γ (iteration head w b r v)) : Derives Γ (step head w u v) := by
  have hua := StructuralListProjectionRecursion.iteration_zero head w a r u hr hu
  have hvb := StructuralListProjectionRecursion.iteration_zero head w b r v hr hv
  exact step_output_subst head w u b v (eq_symm hvb) (step_input_subst head w a u b (eq_symm hua) hab)

use_formula_proofs RawCodeShiftStep.coupled_empty []

use_formula_proofs RawCodeShiftStep.successor_point [
  RawCodeProjectionRecursion => StructuralListProjectionRecursion,
  RawCodeProjection => StructuralListProjection]

use_formula_proofs RawCodeShiftStep.coupled_successor []
end PPAC.Migration.Internal.StructuralListShiftStep
