import PPAC.Migration.Internal.NaturalMultiplicationShiftSyntax

/-! 左后继乘法步：实际旧积、旧和及重排后的中间和，不作宿主代数化简。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationShiftStep
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax NaturalAdditionSyntax ZFArithmetic
open NaturalMultiplicationSyntax (product product_rename existsProduct existsProduct_rename)
open NaturalMultiplicationShiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem zero_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n p r : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) (hn : Derives Γ (empty n))
    (hp : Derives Γ (product w a n p)) (hr : Derives Γ (sum w p n r)) : Derives Γ (product w b n r) := by
  have hp0 := NaturalMultiplicationLaws.zero_forward w a n p hn hp
  have hrp := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w) w p n r hn hr
  have hr0 := NaturalMultiplicationLaws.empty_subst p r (eq_symm hrp) hp0
  have hbW := OmegaStructureAlgebra.successor_member w b a (ZFContext.arithmetic hZ).base.extensionality hw ha hb
  exact mul_zero hZ w b n r hw hbW hn hr0

theorem advance {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n s p0 r0 p r : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a b n)) (hs : Derives Γ (successor s n))
    (hp0 : Derives Γ (product w a n p0)) (hr0 : Derives Γ (sum w p0 n r0))
    (hp : Derives Γ (product w a s p)) (hr : Derives Γ (sum w p s r)) : Derives Γ (product w b s r) := by
  have hp0W := mul_range hZ _ _ _ _ hw hp0
  have hr0W := add_range hZ _ _ _ _ hw hp0W hr0
  have hk := add_exists hZ w r0 a hw hr0W ha
  obtain_object [change] K := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc r0.castSucc a.castSucc (Fin.last m))
    from hk in Ξ : Γ
  have hZK : ZFContext.Evidence Ξ := ZFContext.under hZ K
  move_facts (under · K) with [hw => hwK, hb => hbK : successor_rename, hi => hiK : property_rename,
    hs => hsK : successor_rename, hp0 => hp0K : product_rename, hr0 => hr0K : sum_rename, hp => hpK : product_rename,
    hr => hrK : sum_rename]
  have hK : Derives Ξ K := .hyp (Or.inl rfl)
  have hpa := mul_succ_forward hZK _ _ _ _ _ _ hwK (under ha K) (under hn K) hsK hp0K hpK
  have hpn := NaturalAdditionReassociation.swap_middle hZK _ _ _ _ _ _ _ hwK (under hp0W K) (under hn K) (under ha K) hr0K hpa (.conjR hK)
  have hpW := mul_range hZK _ _ _ _ hwK hpK
  have hrS := add_succ_forward hZK _ _ _ _ _ _ hwK hpW (under hn K) hsK hpn hrK
  have hrb := add_succ_backward hZK _ _ _ _ _ _ hwK (under hr0W K) (under ha K) hbK (.conjR hK) hrS
  have hm0 := property_at _ _ _ _ _ _ hiK hp0K hr0K
  have hbW := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic hZK).base.extensionality hwK (under ha K) hbK
  simpa only [Formula.raise, product_rename] using mul_succ_backward hZK _ _ _ _ _ _ hwK hbW (under hn K) hsK hm0 hrb

theorem step_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n s p r : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a b n)) (hs : Derives Γ (successor s n))
    (hp : Derives Γ (product w a s p)) (hr : Derives Γ (sum w p s r)) : Derives Γ (product w b s r) := by
  have hp0 := mul_exists hZ w a n hw ha hn
  obtain_object [change] P := (Formula.mem (Fin.last m) w.castSucc).conj (product w.castSucc a.castSucc n.castSucc (Fin.last m))
    from hp0 in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ P
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw P
  have hP1 : Derives Ξ P := .hyp (Or.inl rfl)
  have hr0 := add_exists hZ1 w.castSucc (Fin.last m) n.castSucc hw1 (.conjL hP1) (under hn P)
  obtain_object [change] R := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (sum w.castSucc.castSucc (Fin.last m).castSucc n.castSucc.castSucc (Fin.last (m+1)))
    from hr0 in Δ : Ξ
  have lift {f : Formula m} (h : Derives Γ f) : Derives Δ f.raise.raise := under (under h P) R
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under hZ1 R
  move_facts lift with [hw => hw2, hb => hb2 : successor_rename, hi => hi2 : property_rename,
    hs => hs2 : successor_rename, hp => hp2 : product_rename, hr => hr2 : sum_rename]
  have hP : Derives Δ P.raise := under hP1 R
  have hpOld : Derives Δ (product w.castSucc.castSucc a.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc) := by
    simpa only [P, Formula.raise, Formula.rename, product_rename] using Derives.conjR hP
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  simpa only [Formula.raise, product_rename] using advance hZ2 _ _ _ _ _ _ _ _ _ hw2 (lift ha) hb2 (lift hn) hi2 hs2 hpOld (.conjR hR) hp2 hr2
end PPAC.Migration.Internal.NaturalMultiplicationShiftStep
