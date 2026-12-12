import PPAC.Migration.Internal.SyntaxMixedFormulaState

/-! 混合合法元数据实际取得自然状态见证；不使用仅IndexMap的旧legal。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaStateExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxForestSyntax SyntaxMixedFormulaStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs StateExistence.actual_exists [SyntaxRenameState => SyntaxMixedFormulaState]

end PPAC.Migration.Internal.SyntaxMixedFormulaStateExistence
