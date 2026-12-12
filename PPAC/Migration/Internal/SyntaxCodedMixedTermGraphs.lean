import PPAC.Migration.Internal.SyntaxCodedMixedTermSyntax

/-! 任意实际环境解码图识别同一个原数值参数混合项替换；内部图见证经原等词规则对齐。 -/
namespace PPAC.Migration.Internal.SyntaxCodedMixedTermGraphs
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxCodedMixedTermSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule subst_bound_graph for SyntaxMixedTermSyntax.substituted ()
    [w r s a b c d n q] along r => V using he hq

object_subst_rule subst_free_graph for SyntaxMixedTermSyntax.substituted ()
    [w r s a b c d n q] along s => V using he hq

theorem at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q r s : Fin m)
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encodings w r s a b c d R S))
    (hq : Derives Γ (substituted w R S a b c d n q)) : Derives Γ (SyntaxMixedTermSyntax.substituted w r s a b c d n q) := by
  obtain_objects 2, B := body w R S a b c d n q in Δ : Γ
    via (SyntaxRenameBinders.eliminate_2 B _ hq)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · B) with [he ⇒ he2 normalize [Formula.raise, SyntaxMixedImageCodeSyntax.encodings_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have eq := SyntaxMixedImageCodePairs.graphs_unique (SyntaxRenameBinders.zf_under_2 hZ B) w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc r.castSucc.castSucc s.castSucc.castSucc (.conjL hB) he2
  have hr := subst_bound_graph w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc r.castSucc.castSucc (.conjL eq) (.conjR hB)
  have hs := subst_free_graph w.castSucc.castSucc r.castSucc.castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc s.castSucc.castSucc (.conjR eq) hr
  exact of_eq (by simp only [Formula.raise, SyntaxMixedTermSyntax.substituted_rename]) hs

theorem at_graphs_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q r s : Fin m)
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encodings w r s a b c d R S)) :
    Derives Γ ((substituted w R S a b c d n q).iff (SyntaxMixedTermSyntax.substituted w r s a b c d n q)) := by
  apply Derives.conjImpI
  · exact at_graphs (ZFContext.add hZ _) w R S a b c d n q r s (add he _) (.hyp (Or.inl rfl))
  · exact intro_substituted w R S a b c d n q r s (add he _) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.SyntaxCodedMixedTermGraphs
