import PPAC.Migration.Internal.SyntaxMixedTermExistence

/-! 混合项像仍有唯一输出；仅源码恢复索引，目标bound/free类别不参与唯一性假设。 -/
namespace PPAC.Migration.Internal.SyntaxMixedTermUnique
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax SyntaxMixedTermSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem from_branch {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (w r s a b c d n q v : Fin m) (hw : Derives Γ (omega w))
    (hb : Derives Γ (branch bound w (SyntaxIndexMapSyntax.selectMap bound r s) (SyntaxTermSyntax.limit bound a b) n q))
    (hv : Derives Γ (substituted w r s a b c d n v)) : Derives Γ (.equal q v) := by
  obtain_object B := branchBody bound w (SyntaxIndexMapSyntax.selectMap bound r s) (SyntaxTermSyntax.limit bound a b) n q
    from hb in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hv => hv1 : substituted_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hk := SyntaxMixedTermKnown.at_code hZ1 bound w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc v.castSucc (Fin.last m)
    hw1 (.conjL hv1) (.conjL (.conjR hB))
  have heV := Derives.conjR (.impE (.conjL hk) hv1)
  have heQ : Derives Δ (edge (SyntaxIndexMapSyntax.selectMap bound r.castSucc s.castSucc) (Fin.last m) q.castSucc) :=
    of_eq (by simp only [SyntaxIndexMapSyntax.selectMap_map]) (.conjR (.conjR hB))
  have hm := SyntaxTermImageSyntax.selected bound _ _ _ _ _ _ _ (.conjL hv1)
  exact GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic hZ1).base.extensionality
    (SyntaxTermImageSyntax.image_function _ _ _ _ _ hm) heQ heV

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n q v : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (substituted w r s a b c d n q))
    (hv : Derives Γ (substituted w r s a b c d n v)) : Derives Γ (.equal q v) := by
  apply Derives.disjE (.conjR hq)
  · exact from_branch (ZFContext.add hZ _) true w r s a b c d n q v (add hw _) (.hyp (Or.inl rfl)) (add hv _)
  · exact from_branch (ZFContext.add hZ _) false w r s a b c d n q v (add hw _) (.hyp (Or.inl rfl)) (add hv _)

end PPAC.Migration.Internal.SyntaxMixedTermUnique
