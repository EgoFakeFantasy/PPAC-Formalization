import PPAC.Migration.Internal.SyntaxRenameTagCases

/-! 原逻辑字段和普通/提升子判断的对象等词替换。 -/
namespace PPAC.Migration.Internal.SyntaxRenameLogicalSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

object_subst_rule check_source (advance : Bool) for SyntaxRenameRecursiveSyntax.check (advance)
    [w x r s a b c d q] along x => z1 using he hp

object_subst_rule single_child (tag : Nat) for SyntaxLogicalSyntax.singleCode (tag)
    [w x n] along x => z1 using he hp

object_subst_rule binary_x (kind : Fin 4) for SyntaxLogicalSyntax.binaryCode (kind)
    [w x y n] along x => z1 using he hp

object_subst_rule binary_y (kind : Fin 4) for SyntaxLogicalSyntax.binaryCode (kind)
    [w x y n] along y => z1 using he hp

end PPAC.Migration.Internal.SyntaxRenameLogicalSubst
