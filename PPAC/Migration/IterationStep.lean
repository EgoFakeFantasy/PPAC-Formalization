import PPAC.Migration.IterationValues

/-! 传递域中，内部后继的共同位置具有共同前驱；用原exE保留前驱输出见证。 -/
namespace PPAC.Migration.IterationStep
open Source SourceAlgebra SourceLogic OmegaSyntax OmegaStructureSyntax GraphSyntax IterationSyntax

theorem predecessor_member {m} {Γ : Context m} (d j k : Fin m)
    (ht : Derives Γ (transitive d)) (hs : Derives Γ (successor k j)) (hk : Derives Γ (.mem k d)) :
    Derives Γ (.mem j d) :=
  .impE (RestrictionSyntax.subset_at k d j (.impE (transitive_at d k ht) hk)) (InsertLogic.new_member k j j hs)

theorem successor_agrees {m} {Γ : Context m} (f g d e z a j k : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (track f d z a)) (hg : Derives Γ (track g e z a))
    (hd : Derives Γ (transitive d)) (hc : Derives Γ (transitive e))
    (hj : Derives Γ (commonAt f g d e j)) (hs : Derives Γ (successor k j))
    (hkd : Derives Γ (.mem k d)) (hke : Derives Γ (.mem k e)) : Derives Γ (agreesAt f g k) := by
  have hjd := predecessor_member d j k hd hs hkd
  have hje := predecessor_member e j k hc hs hke
  have ha : Derives Γ (agreesAt f g j) := .impE (.impE hj hjd) hje
  have hu := GraphProperties.output_exists f d j (.conjL hf) hjd
  obtain_object [change] U := edge f.castSucc j.castSucc (Fin.last m) from hu in Γu : Γ
  have heU : Derives Γu (Source.SetLanguage.extensionality.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using under he U
  have hfU : Derives Γu (next f.castSucc) := by
    simpa only [Formula.raise, next_rename] using under (.conjR (.conjR hf)) U
  move_facts (under · U) with [hg => hgU : track_rename, ha => haU : agreesAt_rename, hs => hsU : successor_rename]
  have hjeU : Derives Γu (.mem j.castSucc e.castSucc) := under hje U
  have hv := GraphProperties.output_exists g.castSucc e.castSucc j.castSucc (.conjL hgU) hjeU
  obtain_object [change] V := edge g.castSucc.castSucc j.castSucc.castSucc (Fin.last (m+1)) from hv in Γv : Γu
  move_facts (under · V) with [heU => heV : closed_rename, hfU => hfV : next_rename]
  have hgV : Derives Γv (next g.castSucc.castSucc) := by
    simpa only [Formula.raise, next_rename] using under (.conjR (.conjR hgU)) V
  move_facts (under · V) with [haU => haV : agreesAt_rename, hsU => hsV : successor_rename]
  have hU : Derives Γu U := .hyp (Or.inl rfl)
  have hUV : Derives Γv (edge f.castSucc.castSucc j.castSucc.castSucc (Fin.last m).castSucc) := by
    simpa only [Formula.raise, U, edge_rename] using under hU V
  have hV : Derives Γv V := .hyp (Or.inl rfl)
  have hr := IterationValues.step_agrees f.castSucc.castSucc g.castSucc.castSucc j.castSucc.castSucc k.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1)) heV hfV hgV hsV haV hUV hV
  simpa only [Formula.raise, agreesAt_rename] using hr

theorem successor_common {m} {Γ : Context m} (f g d e z a j k : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (track f d z a)) (hg : Derives Γ (track g e z a))
    (hd : Derives Γ (transitive d)) (hc : Derives Γ (transitive e))
    (hj : Derives Γ (commonAt f g d e j)) (hs : Derives Γ (successor k j)) :
    Derives Γ (commonAt f g d e k) := by
  apply Derives.impI
  apply Derives.impI
  exact successor_agrees f g d e z a j k (add (add he _) _) (add (add hf _) _) (add (add hg _) _)
    (add (add hd _) _) (add (add hc _) _) (add (add hj _) _) (add (add hs _) _)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))
end PPAC.Migration.IterationStep
