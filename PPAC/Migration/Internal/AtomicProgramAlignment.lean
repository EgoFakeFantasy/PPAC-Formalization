import PPAC.Migration.Internal.OriginalMemberProgram

/-! 实际原子程序源字段的对象等词对齐；不调用宿主字段数组。 -/
namespace PPAC.Migration.Internal.AtomicProgramAlignment
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

theorem member_symbol_subst {m} {Γ : Context m} (w s t x y n : Fin m)
    (he : Derives Γ (.equal s t)) (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n)) :
    Derives Γ (SyntaxAtomSyntax.memberCode w t x y n) := by
  subst_object he in hn at_matrix
    (SyntaxAtomSyntax.memberCode w.castSucc (Fin.last m) x.castSucc y.castSucc n.castSucc) via [SyntaxAtomSyntax.memberCode_rename]

end PPAC.Migration.Internal.AtomicProgramAlignment
