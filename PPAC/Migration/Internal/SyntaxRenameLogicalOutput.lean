import PPAC.Migration.Internal.SyntaxRenameLogicalKnown

/-! 内部 Earlier 下七类逻辑原构造的实际唯一输出及六内部参数 Property 推进。 -/
namespace PPAC.Migration.Internal.SyntaxRenameLogicalOutput
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameOutputSyntax SyntaxMapCodeSyntax SyntaxLogicalSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem single_fiber_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (valid : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w R S r s a b c d n x : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (singleCode tag w x n)) : Derives Γ (fiber w R S a b c d n) := by
  have hx := SyntaxRenameLogicalExistence.single_exists_at_graphs hZ tag advance valid w R S r s a b c d n x hw he hi hr hs hc
  obtain_object hQ : Q from hx in Ξ : Γ
  have hu : Derives Ξ (raised_coords% uniqueOutput 1 (w R S a b c d n) (Fin.last m)) := by
    assume_object [1] V in_context Δ
    have hZ2 := ZFContext.under (ZFContext.under hZ Q) V
    carry_facts Δ via (under · V) with [(under (hw) Q) ⇒ hw2 normalize [Formula.raise, omega_rename],
      (under (he) Q) ⇒ he2 normalize [Formula.raise, earlier_rename],
      (under (hr) Q) ⇒ hr2 normalize [Formula.raise, encoded_rename],
      (under (hs) Q) ⇒ hs2 normalize [Formula.raise, encoded_rename],
      (under (hc) Q) ⇒ hc2 normalize [Formula.raise, singleCode_rename],
      hQ ⇒ hGiven normalize [Q, Formula.raise, SyntaxRenameJudgmentSyntax.renamed_rename]]
    exact raised_coords% (SyntaxRenameLogicalKnown.single_unique_at_graphs hZ2 tag advance valid) 2 (w R S r s a b c d n) (Fin.last (m+1)) (Fin.last m).castSucc x.castSucc.castSucc hw2 he2 hr2 hs2 hc2 (.hyp (Or.inl rfl)) hGiven
  have ho := raised_coords% intro_fiber 1 (w R S a b c d n) (Fin.last m) hQ hu
  exact of_eq (fiber_rename w R S a b c d n Fin.castSucc).symm ho

theorem single_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (valid : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w R S a b c d n x : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (singleCode tag w x n)) : Derives Γ (fiber w R S a b c d n) := by
  obtain_object G from (Derives.conjL (.conjR hi)) in Ξ : Γ
  have hs1 : Derives Ξ (mapCode w.castSucc b.castSucc d.castSucc S.castSucc) := of_eq (mapCode_rename w b d S Fin.castSucc) (under (Derives.conjR (.conjR hi)) G)
  obtain_object H from hs1 in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ G) H
  carry_facts Δ via (under · H) with [(under (hw) G) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (he) G) ⇒ he2 normalize [Formula.raise, earlier_rename],
    (under (hi) G) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) G) ⇒ hc2 normalize [Formula.raise, singleCode_rename]]
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have hr2 : Derives Δ (encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc R.castSucc.castSucc) := of_eq (encoded_rename _ _ _ _ _ Fin.castSucc) (under hG H)
  have ho := single_fiber_at_graphs hZ2 tag advance valid w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc x.castSucc.castSucc hw2 he2 hi2 hr2 (.hyp (Or.inl rfl)) hc2
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

theorem single_property_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (valid : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w n x : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n))
    (hc : Derives Γ (singleCode tag w x n)) : Derives Γ (property w n) := by
  assume_object [6] I in_context Δ
  have hw6 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under_6 hw I)
  have he6 : Derives Δ (earlier w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, earlier_rename]) (under_6 he I)
  have hc6 : Derives Δ (singleCode tag w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, singleCode_rename]) (under_6 hc I)
  exact single_fiber (zf_under_6 hZ I) tag advance valid w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc hw6 he6 (.hyp (Or.inl rfl)) hc6

theorem binary_fiber_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w R S r s a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (binaryCode kind w x y n)) : Derives Γ (fiber w R S a b c d n) := by
  have hx := SyntaxRenameLogicalExistence.binary_exists_at_graphs hZ kind w R S r s a b c d n x y hw he hi hr hs hc
  obtain_object hQ : Q from hx in Ξ : Γ
  have hu : Derives Ξ (raised_coords% uniqueOutput 1 (w R S a b c d n) (Fin.last m)) := by
    assume_object [1] V in_context Δ
    have hZ2 := ZFContext.under (ZFContext.under hZ Q) V
    carry_facts Δ via (under · V) with [(under (hw) Q) ⇒ hw2 normalize [Formula.raise, omega_rename],
      (under (he) Q) ⇒ he2 normalize [Formula.raise, earlier_rename],
      (under (hr) Q) ⇒ hr2 normalize [Formula.raise, encoded_rename],
      (under (hs) Q) ⇒ hs2 normalize [Formula.raise, encoded_rename],
      (under (hc) Q) ⇒ hc2 normalize [Formula.raise, binaryCode_rename],
      hQ ⇒ hGiven normalize [Q, Formula.raise, SyntaxRenameJudgmentSyntax.renamed_rename]]
    exact raised_coords% (SyntaxRenameLogicalKnown.binary_unique_at_graphs hZ2 kind) 2 (w R S r s a b c d n) (Fin.last (m+1)) (Fin.last m).castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 he2 hr2 hs2 hc2 (.hyp (Or.inl rfl)) hGiven
  have ho := raised_coords% intro_fiber 1 (w R S a b c d n) (Fin.last m) hQ hu
  exact of_eq (fiber_rename w R S a b c d n Fin.castSucc).symm ho

theorem binary_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w R S a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (binaryCode kind w x y n)) : Derives Γ (fiber w R S a b c d n) := by
  obtain_object G from (Derives.conjL (.conjR hi)) in Ξ : Γ
  have hs1 : Derives Ξ (mapCode w.castSucc b.castSucc d.castSucc S.castSucc) := of_eq (mapCode_rename w b d S Fin.castSucc) (under (Derives.conjR (.conjR hi)) G)
  obtain_object H from hs1 in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ G) H
  carry_facts Δ via (under · H) with [(under (hw) G) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (he) G) ⇒ he2 normalize [Formula.raise, earlier_rename],
    (under (hi) G) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) G) ⇒ hc2 normalize [Formula.raise, binaryCode_rename]]
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have hr2 : Derives Δ (encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc R.castSucc.castSucc) := of_eq (encoded_rename _ _ _ _ _ Fin.castSucc) (under hG H)
  have ho := binary_fiber_at_graphs hZ2 kind w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc hw2 he2 hi2 hr2 (.hyp (Or.inl rfl)) hc2
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

theorem binary_property_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w n x y : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n))
    (hc : Derives Γ (binaryCode kind w x y n)) : Derives Γ (property w n) := by
  assume_object [6] I in_context Δ
  have hw6 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under_6 hw I)
  have he6 : Derives Δ (earlier w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, earlier_rename]) (under_6 he I)
  have hc6 : Derives Δ (raised_coords% (binaryCode kind) 6 (w x y n)) := of_eq (by simp only [Formula.raise, binaryCode_rename]) (under_6 hc I)
  exact binary_fiber (zf_under_6 hZ I) kind w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc hw6 he6 (.hyp (Or.inl rfl)) hc6

end PPAC.Migration.Internal.SyntaxRenameLogicalOutput
