import PPAC.Migration.Internal.AbstractBinderReadAtLift
import PPAC.Migration.Internal.InstantiateUniformInductionRules

/-! 真实mode2提升后的子frame直接给出历史读取，无A=C或H=S假设。 -/
namespace PPAC.Migration.Internal.InstantiateBinderReadAtLift
open Source SourceAlgebra SourceLogic OmegaSyntax

use_formula_proofs AbstractBinderReadAtLift.modeProgram [
  abstractQuantifierHistory => instantiationQuantifierHistory,
  AbstractUniformInductionRules => InstantiateUniformInductionRules]

end PPAC.Migration.Internal.InstantiateBinderReadAtLift
