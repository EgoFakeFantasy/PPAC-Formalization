import PPAC.Migration.GraphFamilyFunction
import PPAC.Migration.GraphPointwise
import PPAC.Migration.RestrictionAlgebra
import PPAC.Migration.TransitiveCoverLogic

/-! 任意内部相容图族的并限制到某成员完整定义域时，实际等于该成员；不重新选历史。 -/
namespace PPAC.Migration.GraphFamilyRestriction
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax GraphLogic InsertSyntax RestrictionSyntax
open GraphFamilySyntax GraphFamilyEdges

theorem edge_to_member {m} {Γ : Context m} (g c h d x y : Fin m)
    (hu : Derives Γ (unionOf g c)) (hc : Derives Γ (compatible c)) (hm : Derives Γ (.mem h c))
    (hf : Derives Γ (functionOn h d)) (hx : Derives Γ (.mem x d)) (hy : Derives Γ (edge g x y)) :
    Derives Γ (edge h x y) := by
  have hv := GraphProperties.output_exists h d x hf hx
  obtain_object [change] V := edge h.castSucc x.castSucc (Fin.last m) from hv in Ξ : Γ
  move_facts (under · V) with [hu => huV : unionOf_rename, hc => hcV : compatible_rename]
  have hmV : Derives Ξ (.mem h.castSucc c.castSucc) := under hm V
  carry_facts Ξ via (under · V) with [hy ⇒ hyV normalize [Formula.raise, edge_rename]]
  have hV : Derives Ξ V := .hyp (Or.inl rfl)
  have hgv := edge_into_union g.castSucc c.castSucc h.castSucc x.castSucc (Fin.last m) huV hmV hV
  have heq := GraphFamilyValues.single_valued g.castSucc c.castSucc x.castSucc (Fin.last m) y.castSucc huV hcV hgv hyV
  simpa only [Formula.raise, edge_rename] using GraphPointwiseSyntax.edge_subst_output h.castSucc x.castSucc (Fin.last m) y.castSucc heq hV

theorem member_restriction {m} {Γ : Context m} (g c h d : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hu : Derives Γ (unionOf g c)) (hc : Derives Γ (compatible c)) (hm : Derives Γ (.mem h c))
    (hf : Derives Γ (functionOn h d)) : Derives Γ (restrict h g d) := by
  apply Derives.allI
  let Δ := Context.image Formula.raise Γ
  have he' : Derives Δ (Source.SetLanguage.extensionality.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using Derives.rename Fin.castSucc he
  have hu' : Derives Δ (unionOf g.castSucc c.castSucc) := by
    simpa only [Formula.raise, unionOf_rename] using Derives.rename Fin.castSucc hu
  have hc' : Derives Δ (compatible c.castSucc) := by
    simpa only [Formula.raise, compatible_rename] using Derives.rename Fin.castSucc hc
  have hm' : Derives Δ (.mem h.castSucc c.castSucc) := Derives.rename Fin.castSucc hm
  carry_facts Δ via (Derives.rename Fin.castSucc) with [hf ⇒ hf' normalize [Formula.raise, functionOn_rename]]
  apply Derives.conjI
  · apply Derives.impI
    exact .conjI (.impE (add (subset_at h.castSucc g.castSucc (Fin.last m)
      (TransitiveCoverLogic.subset_union g.castSucc c.castSucc h.castSucc hu' hm')) _) (.hyp (Or.inl rfl)))
      (.impE (add (entries_at h.castSucc d.castSucc (Fin.last m) (.conjL hf')) _) (.hyp (Or.inl rfl)))
  · assume_object P : (Formula.mem (Fin.last m) g.castSucc).conj (entryOn d.castSucc (Fin.last m))
      in_context Γp := Δ with_fact hP
    let B := entryWitnesses d.castSucc (Fin.last m)
    let Ξ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γp))
    apply entry_elim d.castSucc (Fin.last m) _ (.conjR hP)
    have heB : Derives Ξ (Source.SetLanguage.extensionality.rename Fin.elim0) := by
      simpa only [Formula.raise, closed_rename] using OrderedPairElimination.under_two (add he' P) B
    have huB : Derives Ξ (unionOf g.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc) := by
      simpa only [Formula.raise, unionOf_rename] using OrderedPairElimination.under_two (add hu' P) B
    have hcB : Derives Ξ (compatible c.castSucc.castSucc.castSucc) := by
      simpa only [Formula.raise, compatible_rename] using OrderedPairElimination.under_two (add hc' P) B
    have hmB : Derives Ξ (.mem h.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc) :=
      OrderedPairElimination.under_two (add hm' P) B
    carry_facts Ξ via (OrderedPairElimination.under_two · B) with [(add hf' P) ⇒ hfB normalize [Formula.raise, functionOn_rename]]
    have hpB : Derives Ξ (.mem (Fin.last m).castSucc.castSucc g.castSucc.castSucc.castSucc) :=
      OrderedPairElimination.under_two (.conjL hP) B
    have hB : Derives Ξ B := .hyp (Or.inl rfl)
    have hgEdge := edge_intro g.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))
      (Fin.last m).castSucc.castSucc hpB (.conjR hB)
    have hhEdge := raised_coords% edge_to_member 3 (g c h d) (Fin.last (m+1)).castSucc (Fin.last (m+2)) huB hcB hmB hfB (.conjL hB) hgEdge
    exact GraphPointwiseEntries.member_from_edge h.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc
      (Fin.last (m+1)).castSucc (Fin.last (m+2)) heB (.conjR hB) hhEdge
theorem input_into_union {m} {Γ : Context m} (g c h x : Fin m)
    (hu : Derives Γ (unionOf g c)) (hm : Derives Γ (.mem h c)) (hx : Derives Γ (hasEdge h x)) :
    Derives Γ (hasEdge g x) := by
  obtain_object [change] Y := edge h.castSucc x.castSucc (Fin.last m) from hx in Ξ : Γ
  carry_facts Ξ via (under · Y) with [hu ⇒ huY normalize [Formula.raise, unionOf_rename]]
  have hmY : Derives Ξ (.mem h.castSucc c.castSucc) := under hm Y
  have hY : Derives Ξ Y := .hyp (Or.inl rfl)
  have hed := edge_into_union g.castSucc c.castSucc h.castSucc x.castSucc (Fin.last m) huY hmY hY
  simpa only [Formula.raise, hasEdge_rename] using GraphDomainBound.has_edge_intro g.castSucc x.castSucc (Fin.last m) hed

end PPAC.Migration.GraphFamilyRestriction
