import PPAC.Migration.Internal.AbstractBinderCaseBridge
import PPAC.Migration.Internal.InstantiateBinderAdvance

/-! 原两种量词局部分支与真实advanced程序的双条件；字段和后继见证均在对象层消去。 -/
namespace PPAC.Migration.Internal.InstantiateBinderCaseBridge
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractBinderCaseBridge.modeProgram [
  abstractFormulaInductionFrame => instantiationFormulaInductionFrame,
  AbstractUniformInductionSyntax => InstantiateUniformInductionSyntax,
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  AbstractBinderAdvance => InstantiateBinderAdvance]

end PPAC.Migration.Internal.InstantiateBinderCaseBridge
