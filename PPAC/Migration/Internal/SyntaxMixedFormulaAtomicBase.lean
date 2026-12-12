import PPAC.Migration.Internal.SyntaxMixedFormulaNullary

/-! 四类原子共同的六内部参数归纳基础情形；实际原字段由原存在消去取得。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomicBase
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaOutputSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs AtomicBase.equality_property [SyntaxRenameAtomOutput => SyntaxMixedFormulaAtomOutput,
    SyntaxRenameNullary => SyntaxMixedFormulaNullary]
end PPAC.Migration.Internal.SyntaxMixedFormulaAtomicBase
