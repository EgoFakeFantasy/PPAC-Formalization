import PPAC.Migration.GraphFamilySyntax

/-! 任意内部图集合族的并图具有精确的逐成员边关系。 -/
namespace PPAC.Migration.GraphFamilyEdges
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax GraphLogic InsertSyntax InsertLogic GraphFamilySyntax

theorem code_from_union {m} {Γ : Context m} (g f p x y : Fin m)
    (hu : Derives Γ (unionOf g f)) (hm : Derives Γ (.mem p g)) (hk : Derives Γ (ordered p x y)) :
    Derives Γ (memberEdge f x y) := by
  have he := Derives.impE (.conjL (union_at g f p hu)) hm
  obtain_object [change] H := (Formula.mem (Fin.last m) f.castSucc).conj (.mem p.castSucc (Fin.last m)) from he in Γh : Γ
  carry_facts Γh via (under · H) with [hk ⇒ hkH normalize [Formula.raise, ordered_rename]]
  have hH : Derives Γh H := .hyp (Or.inl rfl)
  close_raised [memberEdge_rename] from member_edge_intro f.castSucc (Fin.last m) x.castSucc y.castSucc (.conjL hH)
    (edge_intro (Fin.last m) x.castSucc y.castSucc p.castSucc (.conjR hH) hkH)

theorem edge_from_union {m} {Γ : Context m} (g f x y : Fin m)
    (hu : Derives Γ (unionOf g f)) (he : Derives Γ (edge g x y)) : Derives Γ (memberEdge f x y) := by
  let Q := (Formula.mem (Fin.last m) g.castSucc).conj (ordered (Fin.last m) x.castSucc y.castSucc)
  let Γq := Context.add Q (Context.image Formula.raise Γ)
  apply edge_elim g x y _ he
  carry_facts Γq via (under · Q) with [hu ⇒ huQ normalize [Formula.raise, unionOf_rename]]
  have hQ : Derives Γq Q := .hyp (Or.inl rfl)
  have hr := code_from_union g.castSucc f.castSucc (Fin.last m) x.castSucc y.castSucc huQ (.conjL hQ) (.conjR hQ)
  simpa only [Formula.raise, memberEdge_rename] using hr

theorem edge_into_union {m} {Γ : Context m} (g f h x y : Fin m)
    (hu : Derives Γ (unionOf g f)) (hm : Derives Γ (.mem h f)) (he : Derives Γ (edge h x y)) :
    Derives Γ (edge g x y) := by
  let Q := (Formula.mem (Fin.last m) h.castSucc).conj (ordered (Fin.last m) x.castSucc y.castSucc)
  let Γq := Context.add Q (Context.image Formula.raise Γ)
  apply edge_elim h x y _ he
  carry_facts Γq via (under · Q) with [hu ⇒ huQ normalize [Formula.raise, unionOf_rename]]
  have hmQ : Derives Γq (.mem h.castSucc f.castSucc) := under hm Q
  have hQ : Derives Γq Q := .hyp (Or.inl rfl)
  have hpG := Derives.impE (.conjR (union_at g.castSucc f.castSucc (Fin.last m) huQ))
    (fiber_intro f.castSucc (Fin.last m) h.castSucc hmQ (.conjL hQ))
  close_raised [edge_rename] from edge_intro g.castSucc x.castSucc y.castSucc (Fin.last m) hpG (.conjR hQ)
end PPAC.Migration.GraphFamilyEdges
