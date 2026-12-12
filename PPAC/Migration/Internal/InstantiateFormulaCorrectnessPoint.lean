import PPAC.Migration.Internal.AbstractFormulaCorrectnessPoint
import PPAC.Migration.Internal.InstantiateFullFormulaProgram

/-! mode2完整归纳步：真实历史EX取得／消去，十个变化参数全部内部全称绑定。 -/
namespace PPAC.Migration.Internal.InstantiateFormulaCorrectnessPoint
open Source SourceAlgebra SourceLogic OmegaSyntax FormulaCodeCongruence SyntaxTypeLocalTransfer HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs AbstractFormulaCorrectnessPoint.modeProgram [
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  abstractFormulaInductionFrame => instantiationFormulaInductionFrame,
  AbstractFullFormulaProgram => InstantiateFullFormulaProgram,
  AbstractUniformInductionSyntax => InstantiateUniformInductionSyntax]

end PPAC.Migration.Internal.InstantiateFormulaCorrectnessPoint
