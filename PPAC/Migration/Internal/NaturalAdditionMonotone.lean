import PPAC.Migration.Internal.NaturalDifferencePositive

/-! 以实际内部差值重排加法，证明加法保持并反映真实自然顺序。 -/
namespace PPAC.Migration.Internal.NaturalAdditionMonotone
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic
open NaturalAdditionSyntax (sum sum_rename)
open NaturalAdditionBounds (below below_rename)
open NaturalDifferenceSyntax (witness existsDifference positiveWitness positiveExists)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem translate_difference {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n d x y : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w)) (hd : Derives Γ (.mem d w))
    (hs : Derives Γ (sum w a d b)) (hx : Derives Γ (sum w a n x)) (hy : Derives Γ (sum w b n y)) : Derives Γ (sum w x d y) :=
  NaturalAdditionReassociation.swap_middle hZ w a d n b x y hw ha hd hn hs hx hy

model_hypotheses additiveMonotonicity :=
  {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n x y : Fin m)
  (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
  (hx : Derives Γ (sum w a n x))

model_theorem monotone ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) (hl : Derives Γ (below a b)) : Derives Γ (below x y) := by
  have hd := NaturalDifference.exists_of_below hZ w a b hw ha hb hl
  with_zf hZ as hZ1 : obtain_object [change] D := witness w.castSucc a.castSucc b.castSucc (Fin.last m) from hd in Ξ : Γ
  move_facts (under · D) with [hw => hw1, hx => hx1 : sum_rename, hy => hy1 : sum_rename]
  have hD : Derives Ξ D := .hyp (Or.inl rfl)
  have hxy := translate_difference hZ1 _ _ _ _ _ _ _ hw1 (under ha D) (under hn D) (.conjL hD) (.conjR hD) hx1 hy1
  have hxW := add_range hZ1 _ _ _ _ hw1 (under ha D) hx1
  close_raised [below_rename] from NaturalAdditionBounds.lower_bound (ZFContext.arithmetic hZ1) _ _ _ _ (ZFContext.recAdd hZ1)
    (ZFContext.separation hZ1 NaturalAdditionBounds.matrix) hw1 hxW (.conjL hD) hxy

model_theorem strict_monotone ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) (hl : Derives Γ (.mem a b)) : Derives Γ (.mem x y) := by
  have hd := NaturalDifferencePositive.positive_of_member hZ w a b hw ha hb hl
  with_zf hZ as hZ1 : obtain_object [change] D := positiveWitness w.castSucc a.castSucc b.castSucc (Fin.last m) from hd in Ξ : Γ
  move_facts (under · D) with [hw => hw1, hx => hx1 : sum_rename, hy => hy1 : sum_rename]
  have hD : Derives Ξ D := .hyp (Or.inl rfl)
  have hxy := translate_difference hZ1 _ _ _ _ _ _ _ hw1 (under ha D) (under hn D) (.conjL (.conjL hD)) (.conjR hD) hx1 hy1
  have hxW := add_range hZ1 _ _ _ _ hw1 (under ha D) hx1
  exact NaturalDifferencePositive.sum_positive hZ1 _ _ _ _ hw1 hxW (.conjL (.conjL hD)) hxy (.conjR (.conjL hD))

model_theorem reflect ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) (hl : Derives Γ (below x y)) : Derives Γ (below a b) := by
  have hxW := add_range hZ _ _ _ _ hw ha hx
  apply NaturalOrderBasic.below_of_not_reverse hZ w a b hw ha hb
  apply Derives.impI
  have strict := strict_monotone (ZFContext.add hZ _) w b a n y x (add hw _) (add hb _) (add ha _)
    (add hn _) (add hy _) (add hx _) (.hyp (Or.inl rfl))
  exact NaturalOrderBasic.below_not_reverse (ZFContext.add hZ _) w x y (add hw _) (add hxW _) (add hl _) strict

model_theorem weak_iff ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) : Derives Γ ((below a b).iff (below x y)) := by
  apply Derives.conjImpI
  · exact monotone (ZFContext.add hZ _) _ _ _ _ _ _ (add hw _) (add ha _) (add hb _) (add hn _) (add hx _) (add hy _) (.hyp (Or.inl rfl))
  · exact reflect (ZFContext.add hZ _) _ _ _ _ _ _ (add hw _) (add ha _) (add hb _) (add hn _) (add hx _) (add hy _) (.hyp (Or.inl rfl))

model_theorem strict_reflect ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) (hl : Derives Γ (.mem x y)) : Derives Γ (.mem a b) := by
  have hi := reflect hZ w a b n x y hw ha hb hn hx hy (.disjR hl)
  apply Derives.disjE hi
  · let E := Formula.equal a b
    let Δ := Context.add E Γ
    have hZ1 : ZFContext.Evidence Δ := ZFContext.add hZ E
    have hs := NaturalAdditionTransport.left_subst w a b n x (Derives.hyp (Γ := Δ) (Or.inl rfl)) (add hx E)
    have heq := add_unique hZ1 w b n x y (add hw E) (add hn E) hs (add hy E)
    have hself := UnorderedPairLogic.mem_container_subst y x x (eq_symm heq) (add hl E)
    exact .botE (.impE (NaturalOrderBasic.nonself hZ1 x) hself)
  · exact .hyp (Or.inl rfl)

model_theorem strict_iff ⟪additiveMonotonicity⟫ (hy : Derives Γ (sum w b n y)) : Derives Γ ((Formula.mem a b).iff (.mem x y)) := by
  apply Derives.conjImpI
  · exact strict_monotone (ZFContext.add hZ _) _ _ _ _ _ _ (add hw _) (add ha _) (add hb _) (add hn _) (add hx _) (add hy _) (.hyp (Or.inl rfl))
  · exact strict_reflect (ZFContext.add hZ _) _ _ _ _ _ _ (add hw _) (add ha _) (add hb _) (add hn _) (add hx _) (add hy _) (.hyp (Or.inl rfl))

theorem left_weak_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n x y : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
    (hx : Derives Γ (sum w n a x)) (hy : Derives Γ (sum w n b y)) : Derives Γ ((below a b).iff (below x y)) :=
  weak_iff hZ w a b n x y hw ha hb hn (add_commute hZ w n a x hw hn ha hx) (add_commute hZ w n b y hw hn hb hy)

theorem left_strict_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n x y : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
    (hx : Derives Γ (sum w n a x)) (hy : Derives Γ (sum w n b y)) : Derives Γ ((Formula.mem a b).iff (.mem x y)) :=
  strict_iff hZ w a b n x y hw ha hb hn (add_commute hZ w n a x hw hn ha hx) (add_commute hZ w n b y hw hn hb hy)
end PPAC.Migration.Internal.NaturalAdditionMonotone
