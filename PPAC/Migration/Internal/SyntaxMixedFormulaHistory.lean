import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedFormulaGraphValues

/-! 真实集合值求值的历史本身是完整前段递归图；当前输出是该历史的实际分离状态。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaHistory
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxMixedFormulaEvaluationSyntax
open SyntaxMixedFormulaRecursionSyntax
open SyntaxMixedFormulaRecursionSyntax (one one_map)
open SyntaxMixedFormulaOperatorSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs History.stepHistory []
end PPAC.Migration.Internal.SyntaxMixedFormulaHistory
