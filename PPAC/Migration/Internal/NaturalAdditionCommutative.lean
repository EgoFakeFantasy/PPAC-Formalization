import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalAdditionShift

/-! 用全部内部自然数上的ω归纳证明加法交换，非宿主Nat归纳。 -/
namespace PPAC.Migration.Internal.NaturalAdditionCommutative
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation property {m k} (w a n : Fin m) via r := ⟪∀ u, sum(w, a, n, u) → sum(w, n, a, u)⟫
def matrix : Formula 3 := property 0 1 2

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem property_at {m} {Γ : Context m} (w a n y : Fin m) (hi : Derives Γ (property w a n))
    (hy : Derives Γ (sum w a n y)) : Derives Γ (sum w n a y) := by
  have hp := Derives.allE y hi
  have h : Derives Γ ((sum w a n y).imp (sum w n a y)) := by
    simpa only [property, Formula.instantiate, Formula.rename, sum_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp
  exact .impE h hy

theorem zero_point {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hzsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (empty n))
    (hy : Derives Γ (sum w a n y)) : Derives Γ (sum w n a y) := by
  have hya := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w) w a n y hn hy
  exact output_subst w n a a y (eq_symm hya) (omega_instance% ha from (NaturalAdditionZero.all_left_zero hA w n hc hzsep hw hn) with [sum_rename])

theorem step_point {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a n)) (hs : Derives Γ (successor s n)) (hy : Derives Γ (sum w a s y)) : Derives Γ (sum w s a y) := by
  have ht := NaturalAdditionCore.exists_sum hA w a n hc hw ha hn
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc a.castSucc n.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA T
  move_facts (under · T) with [hc => hcT : closed_rename, hsep => hsepT : closed_rename, hw => hwT,
    hi => hiT : property_rename, hs => hsT : successor_rename, hy => hyT : sum_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hyt := NaturalAdditionLaws.successor_forward hAT _ _ _ _ _ _ hcT hwT (under ha T) (under hn T) hsT (.conjR hT) hyT
  have hna := property_at _ _ _ _ hiT (.conjR hT)
  simpa only [Formula.raise, sum_rename] using NaturalAdditionShift.shift_at hAT _ _ _ _ _ _ hcT hsepT hwT (under hn T) hsT (under ha T) hna hyt

theorem zero_property {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hzsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (empty n)) : Derives Γ (property w a n) := by
  open_universals 1 in Δ : Γ
  raise_facts 1 with [hc => hc' : closed_rename, hzsep => hzsep' : closed_rename, hw => hw' : omega_rename,
    hn => hn' : empty_rename]
  apply Derives.impI
  exact zero_point (ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) _) _ _ _ _ (add hc' _) (add hzsep' _) (add hw' _) (add (Derives.rename Fin.castSucc ha) _) (add hn' _) (.hyp (Or.inl rfl))

theorem step_property {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a n)) (hs : Derives Γ (successor s n)) : Derives Γ (property w a s) := by
  open_universals 1 in Δ : Γ
  raise_facts 1 with [hc => hc' : closed_rename, hsep => hsep' : closed_rename, hw => hw' : omega_rename,
    hi => hi' : property_rename, hs => hs' : successor_rename]
  apply Derives.impI
  exact step_point (ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) _) _ _ _ _ _ (add hc' _) (add hsep' _) (add hw' _)
    (add (Derives.rename Fin.castSucc ha) _) (add (Derives.rename Fin.castSucc hn) _) (add hi' _) (add hs' _) (.hyp (Or.inl rfl))

theorem base {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hzsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) : Derives Γ (OmegaInductionSyntax.base matrix (Source.SetLanguage.args2 w a)) := by
  simp only [OmegaInductionSyntax.base, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hc => hc' : closed_rename, hzsep => hzsep' : closed_rename, hw => hw' : omega_rename]
  exact zero_property (ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) _) _ _ _ hc' hzsep' hw' (carry ha) zero

theorem step {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) : Derives Γ (OmegaInductionSyntax.step matrix (Source.SetLanguage.args2 w a) w) := by
  simp only [OmegaInductionSyntax.step, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  apply ArithmeticContext.successor_clause hA
  intro Δ frame carry member previous next
  move_facts carry with [hc => hc' : closed_rename, hsep => hsep' : closed_rename, hw => hw' : omega_rename]
  exact step_property frame _ _ _ _
    hc' hsep' hw'
    (carry ha)
    member previous next

theorem all_commutative {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hcsep : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0))
    (hssep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hzsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc a.castSucc (Fin.last m)))) := by
  have hi := OmegaInduction.induction_on_omega matrix (Source.SetLanguage.args2 w a) w hcsep hw
    (base hA w a hc hzsep hw ha) (step hA w a hc hssep hw ha)
  simpa only [OmegaInductionSyntax.holds, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second] using hi

theorem commute {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hcsep : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0))
    (hssep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionShift.matrix).rename Fin.elim0))
    (hzsep : Derives Γ ((Source.SetLanguage.separation NaturalAdditionZero.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y)) :
    Derives Γ (sum w n a y) := by
  exact property_at w a n y (omega_instance% hn from (all_commutative hA w a hc hcsep hssep hzsep hw ha) with [property_rename]) hy
end PPAC.Migration.Internal.NaturalAdditionCommutative
