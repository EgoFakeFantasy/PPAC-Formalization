import PPAC.Migration.Internal.SyntaxMixedFormulaOutput

/-! 实际输出纤维对所有候选的唯一性；Property 仅作为真实对象归纳前提消费。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaFiberUnique
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaOutputSyntax SyntaxMixedFormulaJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs FiberUnique.at_unique [SyntaxRenameOutput.input_of_renamed => SyntaxMixedFormulaOutput.input_of_substituted,
    renamed => substituted,
    renamed_rename => substituted_rename]
end PPAC.Migration.Internal.SyntaxMixedFormulaFiberUnique
