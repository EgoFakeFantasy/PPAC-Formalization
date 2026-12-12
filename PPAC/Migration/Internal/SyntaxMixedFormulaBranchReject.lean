import PPAC.Migration.Internal.SyntaxMixedFormulaOutput
import PPAC.Migration.Internal.SyntaxRenameBinders

/-! 已知原源构造时，异标签的所有混合替换分支由原构造器标签单射正式排除。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaBranchReject
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxRenameQuerySyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs BranchReject.single [SyntaxRenameAtomSyntax => SyntaxMixedFormulaAtomSyntax,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax]

end PPAC.Migration.Internal.SyntaxMixedFormulaBranchReject
