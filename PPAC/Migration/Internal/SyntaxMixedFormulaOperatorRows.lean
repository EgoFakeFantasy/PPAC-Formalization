import PPAC.Migration.Internal.SyntaxMixedFormulaOperatorExistence

/-! 原七字段同码单射将任意实际分离行恢复到给定元数据；全部候选字段内部量化。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOperatorRows
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaLocalSyntax SyntaxMixedFormulaOperatorSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs OperatorRows.at_state [SyntaxRenameState => SyntaxMixedFormulaState,
    SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax,
    SyntaxRenameStateSyntax.under_seven => SyntaxRenameStateSyntax.under_seven,
    SyntaxRenameStateSyntax.zf_under_seven => SyntaxRenameStateSyntax.zf_under_seven]
end PPAC.Migration.Internal.SyntaxMixedFormulaOperatorRows
