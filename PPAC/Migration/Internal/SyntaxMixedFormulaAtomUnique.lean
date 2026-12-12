import PPAC.Migration.Internal.SyntaxMixedFormulaAtomicSubst
import PPAC.Migration.Internal.SyntaxRenameAtomicSubst
import PPAC.Migration.Internal.SyntaxCodedMixedTermUnique

/-! 全部真实图和内部候选下的 membership/equality 混合替换唯一性；源字段由原同码单射恢复。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomUnique
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameBinders SyntaxAtomSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs AtomUnique.equality_data_unique [SyntaxRenameAtomSyntax => SyntaxMixedFormulaAtomSyntax,
    SyntaxRenameAtomicSubst => SyntaxMixedFormulaAtomicSubst,
    SyntaxRenameAtomicSubst.equal_x => SyntaxRenameAtomicSubst.equal_x,
    SyntaxRenameAtomicSubst.equal_y => SyntaxRenameAtomicSubst.equal_y,
    SyntaxRenameAtomicSubst.member_x => SyntaxRenameAtomicSubst.member_x,
    SyntaxRenameAtomicSubst.member_y => SyntaxRenameAtomicSubst.member_y,
    SyntaxRenameTermUnique => SyntaxCodedMixedTermUnique]

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomUnique
