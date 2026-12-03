import PPAC.Migration.Internal.NaturalMultiplicationOrderLaws

/-! 内部一、非零乘积的因子下界及平方界，供原配数编码复用。 -/
namespace PPAC.Migration.Internal.NaturalArithmeticBounds
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic
open NaturalAdditionSyntax (sum sum_rename)
open NaturalMultiplicationSyntax (product product_rename)
open NaturalAdditionBounds (below below_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem add_zero_left {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem n w)) : Derives Γ (sum w z n n) := by
  have hall := NaturalAdditionZero.all_left_zero (ZFContext.arithmetic hZ) w z (ZFContext.recAdd hZ)
    (ZFContext.separation hZ NaturalAdditionZero.matrix) hw hz
  have hi : Derives Γ ((Formula.mem n w).imp (sum w z n n)) := by
    simpa only [Formula.instantiate, Formula.rename, sum_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE n hall
  exact .impE hi hn

theorem add_one {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a z e s : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hz : Derives Γ (empty z))
    (he : Derives Γ (successor e z)) (hs : Derives Γ (successor s a)) : Derives Γ (sum w a e s) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  exact add_succ_backward hZ w a z e a s hw ha hzW he (add_zero hZ w a z hw ha hz) hs

theorem unit_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (he : Derives Γ (successor e z))
    (hn : Derives Γ (.mem n w)) (hn0 : Derives Γ (empty n).neg) : Derives Γ (below e n) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  have heW := OmegaStructureAlgebra.successor_member w e z (ZFContext.arithmetic hZ).base.extensionality hw hzW he
  have hd := OmegaStructureAlgebra.decomposition_at w n
    (OmegaStructureInduction.decomposition w (ZFContext.separation hZ OmegaStructureSyntax.splitMatrix) hw) hn
  have ht := OmegaStructureAlgebra.nonzero_predecessor w n hd hn0
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (successor n.castSucc (Fin.last m)) from ht in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ T
  move_facts (under · T) with [hw => hw1, hz => hz1 : empty_rename, he => he1 : successor_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hze := add_zero_left hZ1 _ _ _ hw1 hz1 (under heW T)
  have htn := add_one hZ1 _ _ _ _ _ hw1 (.conjL hT) hz1 he1 (.conjR hT)
  have hzt := add_zero_left hZ1 _ _ _ hw1 hz1 (.conjL hT)
  have hlo := NaturalAdditionBounds.lower_bound (ZFContext.arithmetic hZ1) _ _ _ _ (ZFContext.recAdd hZ1)
    (ZFContext.separation hZ1 NaturalAdditionBounds.matrix) hw1 (under hzW T) (.conjL hT) hzt
  have hout := NaturalAdditionMonotone.monotone hZ1 _ _ _ _ _ _ hw1 (under hzW T) (.conjL hT) (under heW T) hze htn hlo
  simpa only [Formula.raise, below_rename] using hout

theorem factor_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a n p z e : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hz : Derives Γ (empty z)) (he : Derives Γ (successor e z)) (hn0 : Derives Γ (empty n).neg)
    (hp : Derives Γ (product w a n p)) : Derives Γ (below a p) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  have heW := OmegaStructureAlgebra.successor_member w e z (ZFContext.arithmetic hZ).base.extensionality hw hzW he
  have hle := unit_bound hZ w z e n hw hz he hn hn0
  have hu := NaturalMultiplicationAlgebraLaws.right_unit hZ w a z e hw ha hz he
  exact NaturalMultiplicationOrderLaws.left_monotone hZ w e n a a p hw heW hn ha hu hp hle

theorem factor_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a n p : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hn0 : Derives Γ (empty n).neg) (hp : Derives Γ (product w a n p)) : Derives Γ (below a p) := by
  let Z := (Formula.mem (Fin.last m) w.castSucc).conj (empty (Fin.last m))
  let Ξ := Context.add Z (Context.image Formula.raise Γ)
  have hz : Derives Γ (.ex Z) := .conjL (.conjL hw)
  apply Derives.exE (p := Z) hz
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ Z
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw Z
  have hZero : Derives Ξ Z := .hyp (Or.inl rfl)
  have he := Derives.impE (step_at w.castSucc (Fin.last m) (.conjL hw1)) (.conjL hZero)
  obtain_object [change] E := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (successor (Fin.last (m+1)) (Fin.last m).castSucc)
    from he in Δ : Ξ
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under hZ1 E
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw1 E
  have hn02 : Derives Δ (empty n.castSucc.castSucc).neg := by
    simpa only [Formula.raise, Formula.neg, Formula.rename, empty_rename] using under (under hn0 Z) E
  have hp2 : Derives Δ (product w.castSucc.castSucc a.castSucc.castSucc n.castSucc.castSucc p.castSucc.castSucc) := by
    simpa only [Formula.raise, product_rename] using under (under hp Z) E
  have hZero2 : Derives Δ Z.raise := under hZero E
  have hz2 : Derives Δ (empty (Fin.last m).castSucc) := by
    simpa only [Z, Formula.raise, Formula.rename, empty_rename] using Derives.conjR hZero2
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hout := factor_point hZ2 _ _ _ _ _ _ hw2 (under (under ha Z) E) (under (under hn Z) E) hz2 (.conjR hE) hn02 hp2
  simpa only [Formula.raise, below_rename] using hout

theorem square_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a p : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hp : Derives Γ (product w a a p)) : Derives Γ (below a p) := by
  apply SourcePropositional.by_cases (empty a) (below a p)
  · let E := empty a
    let Δ := Context.add E Γ
    have hZ1 : ZFContext.Evidence Δ := ZFContext.add hZ E
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    have hp0 := NaturalMultiplicationLaws.zero_forward w a a p hE (add hp E)
    exact .disjL (OmegaUniversal.empty_unique a p (ZFContext.arithmetic hZ1).base.extensionality hE hp0)
  · exact factor_bound (ZFContext.add hZ _) _ _ _ _ (add hw _) (add ha _) (add ha _) (.hyp (Or.inl rfl)) (add hp _)

theorem below_mem_trans {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b c : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (.mem c w)) (hab : Derives Γ (below a b)) (hbc : Derives Γ (.mem b c)) :
    Derives Γ (.mem a c) := by
  have ht := OrdinalSyntax.transitiveSet_at c b a (.conjL (NaturalOrderBasic.ordinal hZ w c hw hc))
  apply Derives.disjE hab
  · exact mem_subst (eq_symm (.hyp (Or.inl rfl))) (add hbc _)
  · exact .impE (.impE (add ht _) (add hbc _)) (.hyp (Or.inl rfl))

theorem square_strict {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b p q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hp : Derives Γ (product w a a p)) (hq : Derives Γ (product w b b q)) (hab : Derives Γ (.mem a b)) : Derives Γ (.mem p q) := by
  have hr := mul_exists hZ w a b hw ha hb
  obtain_object [change] R := (Formula.mem (Fin.last m) w.castSucc).conj (product w.castSucc a.castSucc b.castSucc (Fin.last m))
    from hr in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ R
  move_facts (under · R) with [hw => hw1, hp => hp1 : product_rename, hq => hq1 : product_rename]
  have hab1 : Derives Ξ (.mem a.castSucc b.castSucc) := under hab R
  have hR : Derives Ξ R := .hyp (Or.inl rfl)
  have hpr := NaturalMultiplicationOrderLaws.left_monotone hZ1 _ _ _ _ _ _ hw1 (under ha R) (under hb R) (under ha R) hp1 (.conjR hR) (.disjR hab1)
  have hb0 : Derives Ξ (empty b.castSucc).neg := by
    apply Derives.impI
    exact .impE (empty_at b.castSucc a.castSucc (.hyp (Or.inl rfl))) (add hab1 _)
  have hrq := NaturalMultiplicationMonotone.strict_monotone hZ1 _ _ _ _ _ _ hw1 (under ha R) (under hb R) (under hb R) hb0 (.conjR hR) hq1 hab1
  have hqW := mul_range hZ1 _ _ _ _ hw1 hq1
  exact below_mem_trans hZ1 _ _ _ _ hw1 hqW hpr hrq
end PPAC.Migration.Internal.NaturalArithmeticBounds
