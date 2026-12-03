import PPAC.Migration.Internal.SyntaxRenameOutputInduction

/-! 全候选输入/实际输出存在的双条件及形式否定；完整内部归纳已关闭。 -/
namespace PPAC.Migration.Internal.SyntaxRenameOutputClassify
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameOutputSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (existsOutput w r s a b c d n)) : Derives Γ (input w r s a b c d n) := by
  obtain_object Q := SyntaxRenameJudgmentSyntax.renamed w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m)
    from he in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw Q)
  have ho := SyntaxRenameOutput.input_of_renamed (ZFContext.under hZ Q) w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m) hw1 (.hyp (Or.inl rfl))
  exact of_eq (input_rename w r s a b c d n Fin.castSucc).symm ho

theorem fiber_iff_input {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n : Fin m)
    (hw : Derives Γ (omega w)) : Derives Γ ((fiber w r s a b c d n).iff (input w r s a b c d n)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact input_of_exists (ZFContext.add hZ _) w r s a b c d n (add hw _) (SyntaxRenameOutput.exists_of_fiber _ _ _ _ _ _ _ _ (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact SyntaxRenameOutputInduction.actual_fiber (ZFContext.add hZ _) w r s a b c d n (add hw _) (.hyp (Or.inl rfl))
end PPAC.Migration.Internal.SyntaxRenameOutputClassify
