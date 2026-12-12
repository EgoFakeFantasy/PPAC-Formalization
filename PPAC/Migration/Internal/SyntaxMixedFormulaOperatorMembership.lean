import PPAC.Migration.Internal.SyntaxMixedFormulaOperatorRows

/-! 混合替换状态集合的全候选成员精确式；实际同码状态恢复全部元数据，排除非自然源与杂项。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOperatorMembership
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaLocalSyntax SyntaxMixedFormulaOperatorSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs OperatorMembership.no_junk [SyntaxRenameOperatorRows => SyntaxMixedFormulaOperatorRows,
    SyntaxRenameState => SyntaxMixedFormulaState,
    SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax]
end PPAC.Migration.Internal.SyntaxMixedFormulaOperatorMembership
