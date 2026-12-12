import PPAC.Migration.Internal.SyntaxRenameQuerySyntax

/-! 原完整历史图上的精确状态读取；实际七字段状态码唯一，读取不使用宿主选择函数。 -/
namespace PPAC.Migration.Internal.SyntaxRenameQuery
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameStateSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem contains_legal {m} {Γ : Context m} (w v r s a b c d q : Fin m)
    (hc : Derives Γ (contains w v r s a b c d q)) : Derives Γ (legal w r s a b c d q) := by
  obtain_object hB : B := (Formula.mem (Fin.last m) v.castSucc).conj
    (raised_coords% state 1 (w r s a b c d q) (Fin.last m)) from hc in Δ : Γ
  exact of_eq (legal_rename w r s a b c d q Fin.castSucc).symm (.conjR (.conjR hB))
end PPAC.Migration.Internal.SyntaxRenameQuery
