import PPAC.Migration.Internal.SyntaxMixedFormulaLogicalOutput

/-! 全11构造的对象输出归纳推进；源分类的全部字段存在前提均被正式消去。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOutputPoint
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaOutputSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs OutputPoint.single_case_property [SyntaxRenameAtomicBase => SyntaxMixedFormulaAtomicBase,
    SyntaxRenameLogicalOutput => SyntaxMixedFormulaLogicalOutput]
end PPAC.Migration.Internal.SyntaxMixedFormulaOutputPoint
