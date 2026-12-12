import PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationExistence

/-! 实际后继域与完整图任意改变时，原混合替换状态求值仍相同；全部候选输出在对象层比较。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationUnique
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxMixedFormulaEvaluationSyntax
open SyntaxMixedFormulaRecursionSyntax
open SyntaxMixedFormulaRecursionSyntax (one one_map)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs EvaluationUnique.graphs_agree [SyntaxRenameRecursionStep => SyntaxMixedFormulaRecursionStep]

end PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationUnique
