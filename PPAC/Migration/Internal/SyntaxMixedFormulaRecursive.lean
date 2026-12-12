import PPAC.Migration.Internal.SyntaxMixedFormulaLocalTransfer

/-! 所有内部候选上的完整混合公式递归双条件；不把状态集合唯一性升级为公式输出码唯一性。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaRecursive
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaJudgmentSyntax SyntaxMixedFormulaRecursiveSyntax SyntaxTypeLocalTransfer FormulaCodeCongruence
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs Recursive.at_step [SyntaxRenameEvaluationExistence => SyntaxMixedFormulaEvaluationExistence,
    SyntaxRenameEvaluationSyntax => SyntaxMixedFormulaEvaluationSyntax,
    SyntaxRenameHistory => SyntaxMixedFormulaHistory,
    SyntaxRenameJudgment => SyntaxMixedFormulaJudgment,
    SyntaxRenameJudgmentState => SyntaxMixedFormulaJudgmentState,
    SyntaxRenameLocalTransfer => SyntaxMixedFormulaLocalTransfer,
    SyntaxRenameOperatorSyntax => SyntaxMixedFormulaOperatorSyntax,
    SyntaxRenameRecursionSyntax => SyntaxMixedFormulaRecursionSyntax,
    SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax,
    renamed => substituted,
    renamed_rename => substituted_rename]
end PPAC.Migration.Internal.SyntaxMixedFormulaRecursive
