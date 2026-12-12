import PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentSyntax

/-! 实际状态集合成员与同一元数据的完整局部判据精确对应；不假定唯一公式输出。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentState
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaLocalSyntax SyntaxMixedFormulaOperatorSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs JudgmentState.contains_natural [SyntaxRenameEvaluationSyntax => SyntaxMixedFormulaEvaluationSyntax,
    SyntaxRenameHistory => SyntaxMixedFormulaHistory,
    SyntaxRenameOperatorMembership => SyntaxMixedFormulaOperatorMembership,
    SyntaxRenameQuery => SyntaxMixedFormulaQuery,
    SyntaxRenameRecursionSyntax => SyntaxMixedFormulaRecursionSyntax,
    SyntaxRenameStateExistence => SyntaxMixedFormulaStateExistence,
    SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax]
end PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentState
