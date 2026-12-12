import PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationUnique

/-! 任意内部原序数递归图的每条边，恰为相应索引的实际后继域混合替换状态求值。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaGraphValues
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxMixedFormulaEvaluationSyntax SyntaxMixedFormulaRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs GraphValues.against_data [SyntaxRenameEvaluationExistence => SyntaxMixedFormulaEvaluationExistence,
    SyntaxRenameEvaluationUnique => SyntaxMixedFormulaEvaluationUnique]
end PPAC.Migration.Internal.SyntaxMixedFormulaGraphValues
