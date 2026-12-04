import PPAC.Migration.Internal.SyntaxMixedImageLiftSyntax

/-! 原Replacement实际取得两张完整混合binder表；同时变换两类项像，再扩展源bound头槽。 -/
namespace PPAC.Migration.Internal.SyntaxMixedImageLiftExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedImageLiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d A C n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxTermImageSyntax.maps w r s a b c d))
    (hm : Derives Γ (SyntaxIndexMapSyntax.maps w R S c d C d))
    (hn : Derives Γ (SyntaxTermSyntax.term w C d n)) (hA : Derives Γ (successor A a)) :
    Derives Γ (existsPair w R S r s a b c d A C n) := by
  let B := raised_coords% SyntaxTermImagePushBoth.both 2 (w R S c d C d r s a b) (Fin.last m).castSucc (Fin.last (m+1))
  let Ξ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γ))
  have he : Derives Γ (.ex (.ex B)) := SyntaxTermImagePushBoth.exists_both hZ w R S c d C d r s a b hw hm hi
  apply SyntaxRenameBinders.eliminate_2 B _ he
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ B
  carry_facts Ξ via (SyntaxRenameBinders.under_2 · B) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename],
    hn ⇒ hn2 normalize [Formula.raise, SyntaxTermSyntax.term_rename],
    hA ⇒ hA2 normalize [Formula.raise, successor_rename]]
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  have ht := raised_coords% SyntaxTermImagePushBoth.target_maps 2 (w R S c d C d r s a b) (Fin.last m).castSucc (Fin.last (m+1)) hB
  obtain_object K := SyntaxTermImagePrefixSyntax.prefixed w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc a.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc (Fin.last (m+2))
    from (SyntaxTermImagePrefixGraph.exists_prefix hZ2 w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc C.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc A.castSucc.castSucc hw2 (.conjL ht) hn2 hA2) in Δ : Ξ
  carry_facts Δ via (under · K) with [hB ⇒ hb3 normalize [B, Formula.raise, SyntaxTermImagePushBoth.both_rename]]
  have hK : Derives Δ K := .hyp (Or.inl rfl)
  have hl := raised_coords% intro_lifted 3 (w R S r s a b c d A C n) (Fin.last (m+2)) (Fin.last (m+1)).castSucc (Fin.last m).castSucc.castSucc hb3 hK
  have ho := raised_coords% intro_pair 3 (w R S r s a b c d A C n) (Fin.last (m+2)) (Fin.last (m+1)).castSucc hl
  exact of_eq (by simp only [Formula.raise, existsPair_rename]) ho

end PPAC.Migration.Internal.SyntaxMixedImageLiftExistence
