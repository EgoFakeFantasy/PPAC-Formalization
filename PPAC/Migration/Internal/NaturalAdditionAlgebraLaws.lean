import PPAC.Migration.Internal.NaturalAdditionCancellation

/-! 前述对象归纳定理的双向代数形式及左抵消。 -/
namespace PPAC.Migration.Internal.NaturalAdditionAlgebraLaws
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem successor_output_subst {m} {Γ : Context m} (x z y : Fin m) (he : Derives Γ (.equal x z))
    (hx : Derives Γ (successor x y)) : Derives Γ (successor z y) := by
  have hi : Derives Γ ((successor (Fin.last m) y.castSucc).instantiate x) := by
    simpa only [Formula.instantiate, successor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hx
  have ho := Derives.eqSubst (successor (Fin.last m) y.castSucc) he hi
  simpa only [Formula.instantiate, successor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

theorem shift_forward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n y z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (sum w b n z)) : Derives Γ (successor z y) := by
  have hyW := NaturalAdditionCore.closure _ _ _ _ hA.base.extensionality hw ha hy
  have hq := Derives.impE (step_at w y (.conjL hw)) hyW
  obtain_object [change] Q := (Formula.mem (Fin.last m) w.castSucc).conj (successor (Fin.last m) y.castSucc) from hq in Ξ : Γ
  have hAQ : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA Q
  move_facts (under · Q) with [hc => hcQ : closed_rename, hsep => hsepQ : closed_rename, hw => hwQ,
    hb => hbQ : successor_rename, hy => hyQ : sum_rename, hz => hzQ : sum_rename]
  have hQ : Derives Ξ Q := .hyp (Or.inl rfl)
  have hsum := NaturalAdditionShift.shift_at hAQ _ _ _ _ _ _ hcQ hsepQ hwQ (under ha Q) hbQ (under hn Q) hyQ (.conjR hQ)
  have heq := NaturalAdditionCore.unique hAQ _ _ _ _ _ hcQ hwQ (under hn Q) hzQ hsum
  simpa only [Formula.raise, successor_rename] using successor_output_subst _ _ _ (eq_symm heq) (.conjR hQ)

theorem associate_backward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b u n v y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionAssociative.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
    (hab : Derives Γ (sum w a b u)) (hv : Derives Γ (sum w b n v)) (hy : Derives Γ (sum w a v y)) : Derives Γ (sum w u n y) := by
  have huW := NaturalAdditionCore.closure _ _ _ _ hA.base.extensionality hw ha hab
  have ht := NaturalAdditionCore.exists_sum hA w u n hc hw huW hn
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc u.castSucc n.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA T
  move_facts (under · T) with [hc => hcT : closed_rename, hsep => hsepT : closed_rename, hw => hwT,
    hab => habT : sum_rename, hv => hvT : sum_rename, hy => hyT : sum_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have haVT := NaturalAdditionAssociative.associate hAT _ _ _ _ _ _ _ hcT hsepT hwT (under ha T) (under hb T) (under hn T) habT hvT (.conjR hT)
  have hvW := NaturalAdditionCore.closure _ _ _ _ hAT.base.extensionality hwT (under hb T) hvT
  have heq := NaturalAdditionCore.unique hAT _ _ _ _ _ hcT hwT hvW haVT hyT
  simpa only [Formula.raise, sum_rename] using output_subst _ _ _ _ _ heq (.conjR hT)

theorem cancel_left {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hcan : Derives Γ ((Source.SetLanguage.separation NaturalAdditionCancellation.matrix).rename Fin.elim0))
    (hcom : Derives Γ ((Source.SetLanguage.separation NaturalAdditionCommutative.matrix).rename Fin.elim0))
    (hshift : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hzero : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
    (hay : Derives Γ (sum w n a y)) (hby : Derives Γ (sum w n b y)) : Derives Γ (.equal a b) :=
  NaturalAdditionCancellation.cancel_right hA w a b n y hc hcan hw ha hb hn
    (NaturalAdditionCommutative.commute hA w n a y hc hcom hshift hzero hw hn ha hay)
    (NaturalAdditionCommutative.commute hA w n b y hc hcom hshift hzero hw hn hb hby)
end PPAC.Migration.Internal.NaturalAdditionAlgebraLaws
