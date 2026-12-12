import PPAC.Migration.Internal.RawCodeShift
import PPAC.Migration.Internal.StructuralListShiftInduction

/-! 原投影一步种子后的真实迭代移位等值和双条件，索引为全部内部自然数。 -/
namespace PPAC.Migration.Internal.StructuralListShift
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListIterationTransport StructuralListShiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs RawCodeShift.shift_equal [
  RawCodeProjectionRecursion => StructuralListProjectionRecursion,
  RawCodeProjection => StructuralListProjection,
  RawCodeShiftInduction => StructuralListShiftInduction]

use_formula_proofs RawCodeShift.shift_forward []

use_formula_proofs RawCodeShift.shift_backward []
end PPAC.Migration.Internal.StructuralListShift
