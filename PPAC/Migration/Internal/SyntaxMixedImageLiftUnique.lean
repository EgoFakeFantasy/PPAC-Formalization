import PPAC.Migration.Internal.SyntaxMixedImageLiftFields

/-! 给定实际目标映射和新头项码的混合binder两表唯一；内部中间表见证不影响结果。 -/
namespace PPAC.Migration.Internal.SyntaxMixedImageLiftUnique
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxRenameQuerySyntax SyntaxMixedImageLiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem prefixed_subst_table {m} {Γ : Context m} (w f F a c d z A g : Fin m)
    (he : Derives Γ (.equal f F)) (hp : Derives Γ (SyntaxTermImagePrefixSyntax.prefixed w f a c d z A g)) :
    Derives Γ (SyntaxTermImagePrefixSyntax.prefixed w F a c d z A g) := by
  subst_object he in hp at_matrix
    (SyntaxTermImagePrefixSyntax.prefixed w.castSucc (Fin.last m) a.castSucc c.castSucc d.castSucc z.castSucc A.castSucc g.castSucc) via [SyntaxTermImagePrefixSyntax.prefixed_rename]

theorem unique_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d A C n k h K H : Fin m)
    (hl : Derives Γ (lifted w R S r s a b c d A C n k h))
    (hL : Derives Γ (lifted w R S r s a b c d A C n K H)) : Derives Γ ((Formula.equal k K).conj (Formula.equal h H)) := by
  obtain_object B := body w R S r s a b c d A C n k h from hl in Ξ : Γ
  carry_facts Ξ via (under · B) with [hL ⇒ hL1 := (lifted_rename w R S r s a b c d A C n K H Fin.castSucc)]
  with_zf (ZFContext.under hZ B) as hZ2 : obtain_object hD : D from hL1 in Δ : Ξ
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  have hb2 : Derives Δ ((raised_coords% SyntaxTermImagePushBoth.both 2 (w R S c d C d r s a b) (Fin.last m).castSucc h.castSucc.castSucc).conj
      (SyntaxTermImagePrefixSyntax.prefixed w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc C.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc A.castSucc.castSucc k.castSucc.castSucc)) :=
    of_eq (by simp only [B, body, Formula.raise, Formula.rename, SyntaxTermImagePushBoth.both_rename, SyntaxTermImagePrefixSyntax.prefixed_rename]) (under hB D)
  have he := SyntaxTermImagePushBoth.unique_pair hZ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.conjL hb2) (.conjL hD)
  have hp := prefixed_subst_table _ _ _ _ _ _ _ _ _ (.conjL he) (.conjR hb2)
  have hk := SyntaxTermImagePrefixGraph.unique hZ2 _ _ _ _ _ _ _ _ _ hp (.conjR hD)
  exact .conjI hk (.conjR he)

end PPAC.Migration.Internal.SyntaxMixedImageLiftUnique
