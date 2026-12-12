import PPAC.Migration.Internal.SyntaxMixedFormulaOutputPoint

/-! 原 Foundation/Separation 在全内部ω上关闭六参数实际输出归纳；不保留 Earlier 前提。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaOutputSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs OutputInduction.matrix [SyntaxRenameFiberUnique => SyntaxMixedFormulaFiberUnique,
    SyntaxRenameJudgmentSyntax.renamed => SyntaxMixedFormulaJudgmentSyntax.substituted,
    SyntaxRenameOutput => SyntaxMixedFormulaOutput,
    SyntaxRenameOutputPoint => SyntaxMixedFormulaOutputPoint]
end PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction
