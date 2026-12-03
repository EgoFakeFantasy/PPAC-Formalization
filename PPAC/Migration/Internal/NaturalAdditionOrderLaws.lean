import PPAC.Migration.Internal.NaturalAdditionBounds

/-! 加法的两侧不降界、正加数严格界及和值为零的精确条件。 -/
namespace PPAC.Migration.Internal.NaturalAdditionOrderLaws
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax NaturalAdditionBounds
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem bounds {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hbound : Derives Γ ((Source.SetLanguage.separation NaturalAdditionBounds.matrix).rename Fin.elim0))
    (hcom : Derives Γ ((Source.SetLanguage.separation NaturalAdditionCommutative.matrix).rename Fin.elim0))
    (hshift : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hzero : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y)) :
    Derives Γ ((below a y).conj (below n y)) :=
  .conjI (lower_bound hA w a n y hc hbound hw ha hn hy)
    (lower_bound hA w n a y hc hbound hw hn ha (NaturalAdditionCommutative.commute hA w a n y hc hcom hshift hzero hw ha hn hy))

theorem strict_right {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hbound : Derives Γ ((Source.SetLanguage.separation NaturalAdditionBounds.matrix).rename Fin.elim0))
    (hsplit : Derives Γ ((Source.SetLanguage.separation OmegaStructureSyntax.splitMatrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y))
    (hn0 : Derives Γ (empty n).neg) : Derives Γ (.mem a y) := by
  have hd := OmegaStructureAlgebra.decomposition_at w n (OmegaStructureInduction.decomposition w hsplit hw) hn
  have hp := OmegaStructureAlgebra.nonzero_predecessor w n hd hn0
  obtain_object [change] P := (Formula.mem (Fin.last m) w.castSucc).conj (successor n.castSucc (Fin.last m)) from hp in Ξ : Γ
  have hAP : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA P
  move_facts (under · P) with [hc => hcP : closed_rename, hbound => hbP : closed_rename, hw => hwP,
    hy => hyP : sum_rename]
  have hP : Derives Ξ P := .hyp (Or.inl rfl)
  have hx := NaturalAdditionCore.exists_sum hAP w.castSucc a.castSucc (Fin.last m) hcP hwP (under ha P) (.conjL hP)
  obtain_object [change] X := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (sum w.castSucc.castSucc a.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))
    from hx in Δ : Ξ
  have hA' : ArithmeticContext.Evidence Δ := ArithmeticContext.under hAP X
  move_facts (under · X) with [hcP => hc' : closed_rename, hbP => hb' : closed_rename, hwP => hw',
    hyP => hy' : sum_rename]
  have hP' : Derives Δ P.raise := under hP X
  have hpW : Derives Δ (.mem (Fin.last m).castSucc w.castSucc.castSucc) := .conjL hP'
  have hps : Derives Δ (successor n.castSucc.castSucc (Fin.last m).castSucc) := by simpa only [P, Formula.raise, Formula.rename, successor_rename] using Derives.conjR hP'
  have hX : Derives Δ X := .hyp (Or.inl rfl)
  have ha' : Derives Δ (.mem a.castSucc.castSucc w.castSucc.castSucc) := under (under ha P) X
  have hs := NaturalAdditionLaws.successor_forward hA' _ _ _ _ _ _ hc' hw' ha' hpW hps (.conjR hX) hy'
  have hlo := lower_bound hA' _ _ _ _ hc' hb' hw' ha' hpW (.conjR hX)
  exact into_successor _ _ _ hlo hs
end PPAC.Migration.Internal.NaturalAdditionOrderLaws
