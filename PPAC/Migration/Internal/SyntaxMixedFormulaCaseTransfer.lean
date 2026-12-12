import PPAC.Migration.Internal.SyntaxMixedFormulaFieldsTransfer

/-! 原存在量词同余保留全部实际字段见证，得到七种逻辑/量词分支的不带历史双条件。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaCaseTransfer
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OrdinalSyntax SyntaxMixedFormulaQuerySyntax FormulaCodeCongruence
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs CaseTransfer.single_iff [SyntaxRenameFieldsTransfer => SyntaxMixedFormulaFieldsTransfer,
    SyntaxRenameLogicalSyntax => SyntaxMixedFormulaLogicalSyntax,
    SyntaxRenameRecursionSyntax => SyntaxMixedFormulaRecursionSyntax,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax]

end PPAC.Migration.Internal.SyntaxMixedFormulaCaseTransfer
