import PPAC.Migration.Internal.SyntaxRenameAtomConstruct

/-! membership/equality 的实际唯一输出纤维；消去所有映射图见证，六参数全部在对象层量化。 -/
namespace PPAC.Migration.Internal.SyntaxRenameAtomOutput
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMapCodeSyntax SyntaxAtomSyntax SyntaxRenameOutputSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem equality_unique_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n q v x y : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (equalCode w x y n))
    (hq : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b c d n q))
    (hv : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b c d n v)) : Derives Γ (.equal q v) := by
  have h1 := SyntaxRenameActualGraphs.atomic_of_renamed hZ 3 2 w R S r s a b c d n q (two x y) hw hr hs hc hq
  have h2 := SyntaxRenameActualGraphs.atomic_of_renamed hZ 3 2 w R S r s a b c d n v (two x y) hw hr hs hc hv
  exact SyntaxRenameAtomUnique.equality_unique hZ w r s a b c d n q v hw h1 h2

theorem equality_fiber_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (equalCode w x y n)) : Derives Γ (fiber w R S a b c d n) := by
  have he := SyntaxRenameAtomConstruct.equality_exists_at_graphs hZ w R S r s a b c d n x y hw hi hr hs hc
  obtain_object hQ : Q from he in Ξ : Γ
  have hu : Derives Ξ (raised_coords% uniqueOutput 1 (w R S a b c d n) (Fin.last m)) := by
    assume_object [1] V in_context Δ
    have hZ2 := ZFContext.under (ZFContext.under hZ Q) V
    carry_facts Δ via (under · V) with [(under (hw) Q) ⇒ hw2 normalize [Formula.raise, omega_rename],
      (under (hr) Q) ⇒ hr2 normalize [Formula.raise, encoded_rename],
      (under (hs) Q) ⇒ hs2 normalize [Formula.raise, encoded_rename],
      (under (hc) Q) ⇒ hc2 normalize [Formula.raise, equalCode_rename],
      hQ ⇒ hGiven normalize [Q, Formula.raise, SyntaxRenameJudgmentSyntax.renamed_rename]]
    exact raised_coords% (equality_unique_at_graphs hZ2) 2 (w R S r s a b c d n) (Fin.last (m+1)) (Fin.last m).castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 hr2 hs2 hc2 (.hyp (Or.inl rfl)) hGiven
  have ho := raised_coords% intro_fiber 1 (w R S a b c d n) (Fin.last m) hQ hu
  exact of_eq (fiber_rename w R S a b c d n Fin.castSucc).symm ho

theorem equality_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (equalCode w x y n)) : Derives Γ (fiber w R S a b c d n) := by
  obtain_object G from (Derives.conjL (.conjR hi)) in Ξ : Γ
  carry_facts Ξ via (under · G) with [(Derives.conjR (.conjR hi)) ⇒ hs1 := (mapCode_rename w b d S Fin.castSucc)]
  obtain_object H from hs1 in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ G) H
  carry_facts Δ via (under · H) with [(under (hw) G) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) G) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) G) ⇒ hc2 normalize [Formula.raise, equalCode_rename]]
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have hr2 : Derives Δ (encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc R.castSucc.castSucc) :=
    of_eq (encoded_rename _ _ _ _ _ Fin.castSucc) (under hG H)
  have ho := equality_fiber_at_graphs hZ2 w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 hi2 hr2 (.hyp (Or.inl rfl)) hc2
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

theorem equality_property_all_parameters {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n x y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (equalCode w x y n)) : Derives Γ (property w n) := by
  assume_object [6] I in_context Δ
  have hw6 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under_6 hw I)
  have hc6 : Derives Δ (raised_coords% equalCode 6 (w x y n)) := of_eq (by simp only [Formula.raise, equalCode_rename]) (under_6 hc I)
  exact equality_fiber (zf_under_6 hZ I) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc hw6 (.hyp (Or.inl rfl)) hc6

theorem membership_unique_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n q v z x y : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (memberCode w z x y n))
    (hq : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b c d n q))
    (hv : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b c d n v)) : Derives Γ (.equal q v) := by
  have h1 := SyntaxRenameActualGraphs.atomic_of_renamed hZ 2 3 w R S r s a b c d n q (three z x y) hw hr hs hc hq
  have h2 := SyntaxRenameActualGraphs.atomic_of_renamed hZ 2 3 w R S r s a b c d n v (three z x y) hw hr hs hc hv
  exact SyntaxRenameAtomUnique.membership_unique hZ w r s a b c d n q v hw h1 h2

theorem membership_fiber_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n z x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (memberCode w z x y n)) : Derives Γ (fiber w R S a b c d n) := by
  have he := SyntaxRenameAtomConstruct.membership_exists_at_graphs hZ w R S r s a b c d n z x y hw hi hr hs hc
  obtain_object hQ : Q from he in Ξ : Γ
  have hu : Derives Ξ (raised_coords% uniqueOutput 1 (w R S a b c d n) (Fin.last m)) := by
    assume_object [1] V in_context Δ
    have hZ2 := ZFContext.under (ZFContext.under hZ Q) V
    carry_facts Δ via (under · V) with [(under (hw) Q) ⇒ hw2 normalize [Formula.raise, omega_rename],
      (under (hr) Q) ⇒ hr2 normalize [Formula.raise, encoded_rename],
      (under (hs) Q) ⇒ hs2 normalize [Formula.raise, encoded_rename],
      (under (hc) Q) ⇒ hc2 normalize [Formula.raise, memberCode_rename],
      hQ ⇒ hGiven normalize [Q, Formula.raise, SyntaxRenameJudgmentSyntax.renamed_rename]]
    exact raised_coords% (membership_unique_at_graphs hZ2) 2 (w R S r s a b c d n) (Fin.last (m+1)) (Fin.last m).castSucc z.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 hr2 hs2 hc2 (.hyp (Or.inl rfl)) hGiven
  have ho := raised_coords% intro_fiber 1 (w R S a b c d n) (Fin.last m) hQ hu
  exact of_eq (fiber_rename w R S a b c d n Fin.castSucc).symm ho

theorem membership_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n z x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (memberCode w z x y n)) : Derives Γ (fiber w R S a b c d n) := by
  obtain_object G from (Derives.conjL (.conjR hi)) in Ξ : Γ
  carry_facts Ξ via (under · G) with [(Derives.conjR (.conjR hi)) ⇒ hs1 := (mapCode_rename w b d S Fin.castSucc)]
  obtain_object H from hs1 in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ G) H
  carry_facts Δ via (under · H) with [(under (hw) G) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) G) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) G) ⇒ hc2 normalize [Formula.raise, memberCode_rename]]
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have hr2 : Derives Δ (encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc R.castSucc.castSucc) :=
    of_eq (encoded_rename _ _ _ _ _ Fin.castSucc) (under hG H)
  have ho := membership_fiber_at_graphs hZ2 w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc z.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 hi2 hr2 (.hyp (Or.inl rfl)) hc2
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

theorem membership_property_all_parameters {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n z x y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (memberCode w z x y n)) : Derives Γ (property w n) := by
  assume_object [6] I in_context Δ
  have hw6 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under_6 hw I)
  have hc6 : Derives Δ (raised_coords% memberCode 6 (w z x y n)) := of_eq (by simp only [Formula.raise, memberCode_rename]) (under_6 hc I)
  exact membership_fiber (zf_under_6 hZ I) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc hw6 (.hyp (Or.inl rfl)) hc6

end PPAC.Migration.Internal.SyntaxRenameAtomOutput
