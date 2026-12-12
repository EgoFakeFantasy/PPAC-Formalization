import PPAC.Migration.Internal.AbstractBinderProgram
import PPAC.Migration.Internal.InstantiateBinderCaseBridge

/-! 实际mode2两个量词的整条运行与实际历史程序对应；统一对象归纳前提仍明确保留。 -/
namespace PPAC.Migration.Internal.InstantiateBinderProgram
open Source SourceAlgebra SourceLogic OmegaSyntax

use_formula_proofs AbstractBinderProgram.modeProgram [
  abstractQuantifierHistory => instantiationQuantifierHistory,
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  AbstractBinderCaseBridge => InstantiateBinderCaseBridge]

end PPAC.Migration.Internal.InstantiateBinderProgram
