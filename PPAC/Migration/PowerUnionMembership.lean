import PPAC.Migration.HierarchyMemberSyntax

/-! 幂集并算子的精确成员公式；正反向均消去实际集合见证。 -/
namespace PPAC.Migration.PowerUnionMembership
open Source SourceAlgebra SourceLogic GraphSyntax RestrictionSyntax PowerSetSyntax
open InsertSyntax PowerUnionSyntax HierarchyMemberSyntax

theorem value_member {m} {Γ : Context m} (a h b w z : Fin m)
    (hb : Derives Γ (.mem b a)) (hv : Derives Γ (PowerValueSyntax.value h b w))
    (hz : Derives Γ (.mem z w)) : Derives Γ (graphMember a h z) := by
  obtain_object [change] V := (edge h.castSucc b.castSucc (Fin.last m)).conj (powerOf w.castSucc (Fin.last m))
    from hv in Ξ : Γ
  have hbV : Derives Ξ (.mem b.castSucc a.castSucc) := under hb V
  have hzV : Derives Ξ (.mem z.castSucc w.castSucc) := under hz V
  have hV : Derives Ξ V := .hyp (Or.inl rfl)
  have hs := Derives.impE (.conjL (power_at w.castSucc (Fin.last m) z.castSucc (.conjR hV))) hzV
  simpa only [Formula.raise, graphMember_rename] using intro_graphMember a.castSucc h.castSucc z.castSucc
    b.castSucc (Fin.last m) (.conjI hbV (.conjI (.conjL hV) hs))

theorem image_member {m} {Γ : Context m} (a h w z : Fin m)
    (hi : Derives Γ (PowerValueSyntax.image a h w)) (hz : Derives Γ (.mem z w)) :
    Derives Γ (graphMember a h z) := by
  let B := (Formula.mem (Fin.last m) a.castSucc).conj
    (PowerValueSyntax.value h.castSucc (Fin.last m) w.castSucc)
  let Ξ := Context.add B (Context.image Formula.raise Γ)
  change Derives Γ (.ex B) at hi
  apply Derives.exE (p := B) hi
  have hzB : Derives Ξ (.mem z.castSucc w.castSucc) := under hz B
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  simpa only [Formula.raise, graphMember_rename] using value_member a.castSucc h.castSucc (Fin.last m)
    w.castSucc z.castSucc (.conjL hB) (.conjR hB) hzB

theorem range_union_member {m} {Γ : Context m} (c a h y z : Fin m)
    (hr : Derives Γ (PowerValueSyntax.range c a h)) (hu : Derives Γ (unionOf y c))
    (hz : Derives Γ (.mem z y)) : Derives Γ (graphMember a h z) := by
  have hx := Derives.impE (.conjL (union_at y c z hu)) hz
  obtain_object [change] W := (Formula.mem (Fin.last m) c.castSucc).conj (.mem z.castSucc (Fin.last m)) from hx in Ξ : Γ
  have hrW : Derives Ξ (PowerValueSyntax.range c.castSucc a.castSucc h.castSucc) := by
    simpa only [Formula.raise, PowerValueSyntax.range_rename] using under hr W
  have hW : Derives Ξ W := .hyp (Or.inl rfl)
  have hi := Derives.impE (.conjL (PowerValueSyntax.range_at c.castSucc a.castSucc h.castSucc (Fin.last m) hrW)) (.conjL hW)
  simpa only [Formula.raise, graphMember_rename] using image_member a.castSucc h.castSucc (Fin.last m) z.castSucc hi (.conjR hW)

theorem range_union_point {m} {Γ : Context m} (c a h y z b v : Fin m)
    (hp : Derives Γ (Source.SetLanguage.powerSet.rename Fin.elim0))
    (hr : Derives Γ (PowerValueSyntax.range c a h)) (hu : Derives Γ (unionOf y c))
    (hb : Derives Γ (.mem b a)) (he : Derives Γ (edge h b v)) (hs : Derives Γ (subset z v)) :
    Derives Γ (.mem z y) := by
  have hx := power_instance v hp
  obtain_object [change] P := powerOf (Fin.last m) v.castSucc from hx in Ξ : Γ
  move_facts (under · P) with [hr => hrP : PowerValueSyntax.range_rename, hu => huP : unionOf_rename]
  have hbP : Derives Ξ (.mem b.castSucc a.castSucc) := under hb P
  move_facts (under · P) with [he => heP : edge_rename, hs => hsP : subset_rename]
  have hP : Derives Ξ P := .hyp (Or.inl rfl)
  have hvalue := PowerValueSyntax.intro_value h.castSucc b.castSucc v.castSucc (Fin.last m) heP hP
  have hi : Derives Ξ (PowerValueSyntax.image a.castSucc h.castSucc (Fin.last m)) := by
    apply Derives.exI b.castSucc
    simp only [Formula.instantiate, Formula.rename, PowerValueSyntax.value_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hbP hvalue
  have hc := Derives.impE (.conjR (PowerValueSyntax.range_at c.castSucc a.castSucc h.castSucc (Fin.last m) hrP)) hi
  have hz := Derives.impE (.conjR (power_at (Fin.last m) v.castSucc z.castSucc hP)) hsP
  exact .impE (.conjR (union_at y.castSucc c.castSucc z.castSucc huP))
    (InsertLogic.fiber_intro c.castSucc z.castSucc (Fin.last m) hc hz)

theorem range_union_back {m} {Γ : Context m} (c a h y z : Fin m)
    (hp : Derives Γ (Source.SetLanguage.powerSet.rename Fin.elim0))
    (hr : Derives Γ (PowerValueSyntax.range c a h)) (hu : Derives Γ (unionOf y c))
    (hz : Derives Γ (graphMember a h z)) : Derives Γ (.mem z y) := by
  let W := graphMemberWitnesses a h z
  let Ξ := Context.add W (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_graphMember a h z _ hz
  move_facts (OrderedPairElimination.under_two · W) with [hp => hpW : closed_rename,
    hr => hrW : PowerValueSyntax.range_rename, hu => huW : unionOf_rename]
  have hW : Derives Ξ W := .hyp (Or.inl rfl)
  exact range_union_point c.castSucc.castSucc a.castSucc.castSucc h.castSucc.castSucc y.castSucc.castSucc z.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1)) hpW hrW huW (.conjL hW) (.conjL (.conjR hW)) (.conjR (.conjR hW))

theorem operation_forward {m} {Γ : Context m} (a h y z : Fin m)
    (hop : Derives Γ (operation a h y)) (hz : Derives Γ (.mem z y)) : Derives Γ (graphMember a h z) := by
  obtain_object [change] C := (PowerValueSyntax.range (Fin.last m) a.castSucc h.castSucc).conj (unionOf y.castSucc (Fin.last m))
    from hop in Ξ : Γ
  have hzC : Derives Ξ (.mem z.castSucc y.castSucc) := under hz C
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  simpa only [Formula.raise, graphMember_rename] using range_union_member (Fin.last m) a.castSucc h.castSucc y.castSucc z.castSucc
    (.conjL hC) (.conjR hC) hzC

theorem operation_backward {m} {Γ : Context m} (a h y z : Fin m)
    (hp : Derives Γ (Source.SetLanguage.powerSet.rename Fin.elim0))
    (hop : Derives Γ (operation a h y)) (hz : Derives Γ (graphMember a h z)) : Derives Γ (.mem z y) := by
  obtain_object [change] C := (PowerValueSyntax.range (Fin.last m) a.castSucc h.castSucc).conj (unionOf y.castSucc (Fin.last m))
    from hop in Ξ : Γ
  move_facts (under · C) with [hp => hpC : closed_rename, hz => hzC : graphMember_rename]
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  exact range_union_back (Fin.last m) a.castSucc h.castSucc y.castSucc z.castSucc hpC (.conjL hC) (.conjR hC) hzC
end PPAC.Migration.PowerUnionMembership
