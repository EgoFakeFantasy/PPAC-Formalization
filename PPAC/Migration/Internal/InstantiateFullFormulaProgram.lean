import PPAC.Migration.Internal.AbstractFullFormulaProgram
import PPAC.Migration.Internal.InstantiateBinderProgram

/-! 在全参数对象归纳前提下，实际mode2全部十一种源公式情况对应同一真实完整程序。 -/
namespace PPAC.Migration.Internal.InstantiateFullFormulaProgram
open Source SourceAlgebra SourceLogic OmegaSyntax FormulaCodeCongruence SyntaxTypeLocalTransfer HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open OriginalAtomicRunDispatch (disj_imp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs AbstractFullFormulaProgram.modeProgram [
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  AbstractFrameAtomic => InstantiateFrameAtomic,
  abstractFormulaInductionFrame => instantiationFormulaInductionFrame,
  AbstractUniformInductionRules => InstantiateUniformInductionRules,
  AbstractBinderProgram => InstantiateBinderProgram,
  AbstractUniformInductionSyntax => InstantiateUniformInductionSyntax]

end PPAC.Migration.Internal.InstantiateFullFormulaProgram
