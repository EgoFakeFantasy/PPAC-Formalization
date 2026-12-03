import PPAC.Migration.Internal.SyntaxRenameQuerySyntax

/-! 原完整历史图上的精确状态读取；实际七字段状态码唯一，读取不使用宿主选择函数。 -/
namespace PPAC.Migration.Internal.SyntaxRenameQuery
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameStateSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem contains_legal {m} {Γ : Context m} (w v r s a b c d q : Fin m)
    (hc : Derives Γ (contains w v r s a b c d q)) : Derives Γ (legal w r s a b c d q) := by
  let B := (Formula.mem (Fin.last m) v.castSucc).conj
    (state w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc (Fin.last m))
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hc
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact of_eq (legal_rename w r s a b c d q Fin.castSucc).symm (.conjR (.conjR hB))
end PPAC.Migration.Internal.SyntaxRenameQuery
