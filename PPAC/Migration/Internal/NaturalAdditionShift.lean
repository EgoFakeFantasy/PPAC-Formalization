import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalAdditionTransport

/-! 左参数后继律经对象ω归纳获得，参数和旧/新和值仍为内部量词。 -/
namespace PPAC.Migration.Internal.NaturalAdditionShift
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax NaturalAdditionTransport
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation property {m k} (w a b n : Fin m) via r :=
  ⟪∀ u u1, sum(w, a, n, u) → successor(u1, u) → sum(w, b, n, u1)⟫
def matrix : Formula 4 := property 0 1 2 3

theorem matrix_pred {m} (ρ : Fin 3 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) (ρ 2) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem property_at {m} {Γ : Context m} (w a b n y z : Fin m) (hi : Derives Γ (property w a b n))
    (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (successor z y)) : Derives Γ (sum w b n z) := by
  have hp := Derives.allE z (Derives.allE y hi)
  have h : Derives Γ ((sum w a n y).imp ((successor z y).imp (sum w b n z))) := by
    simpa only [property, Formula.instantiate, Formula.rename, sum_rename, successor_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp
  exact .impE (.impE h hy) hz

theorem zero_point {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n y z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (empty n)) (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (successor z y)) : Derives Γ (sum w b n z) := by
  have hya := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w) w a n y hn hy
  have hza := successor_input_subst z y a hya hz
  have hbz := OmegaUniversal.successor_unique b z a hA.base.extensionality hb hza
  have hbw := OmegaStructureAlgebra.successor_member w b a hA.base.extensionality hw ha hb
  exact output_subst w b n b z hbz (NaturalAdditionLaws.zero_value hA w b n hc hw hbw hn)

theorem step_point {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n s y z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (.mem n w)) (hi : Derives Γ (property w a b n)) (hs : Derives Γ (successor s n))
    (hy : Derives Γ (sum w a s y)) (hz : Derives Γ (successor z y)) : Derives Γ (sum w b s z) := by
  have ht := NaturalAdditionCore.exists_sum hA w a n hc hw ha hn
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc a.castSucc n.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA T
  move_facts (under · T) with [hc => hcT : closed_rename, hw => hwT, hb => hbT : successor_rename,
    hi => hiT : property_rename, hs => hsT : successor_rename, hy => hyT : sum_rename, hz => hzT : successor_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hyt := NaturalAdditionLaws.successor_forward hAT _ _ _ _ _ _ hcT hwT (under ha T) (under hn T) hsT (.conjR hT) hyT
  have hby := property_at _ _ _ _ _ _ hiT (.conjR hT) hyt
  have hbw := OmegaStructureAlgebra.successor_member _ _ _ hAT.base.extensionality hwT (under ha T) hbT
  simpa only [Formula.raise, sum_rename] using NaturalAdditionLaws.successor_backward hAT _ _ _ _ _ _ hcT hwT hbw (under hn T) hsT hby hzT

theorem zero_property {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (empty n)) : Derives Γ (property w a b n) := by
  open_universals 2 in Δ : Γ
  have hA' := ArithmeticContext.rename (ArithmeticContext.rename hA Fin.castSucc) Fin.castSucc
  raise_facts 2 with [hc => hc' : closed_rename, hw => hw' : omega_rename, hb => hb' : successor_rename,
    hn => hn' : empty_rename]
  apply Derives.impI
  apply Derives.impI
  exact zero_point (ArithmeticContext.add (ArithmeticContext.add hA' _) _) _ _ _ _ _ _ (add (add hc' _) _) (add (add hw' _) _)
    (add (add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc ha)) _) _) (add (add hb' _) _) (add (add hn' _) _)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem step_property {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n s : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (.mem n w)) (hi : Derives Γ (property w a b n)) (hs : Derives Γ (successor s n)) : Derives Γ (property w a b s) := by
  open_universals 2 in Δ : Γ
  have hA' := ArithmeticContext.rename (ArithmeticContext.rename hA Fin.castSucc) Fin.castSucc
  raise_facts 2 with [hc => hc' : closed_rename, hw => hw' : omega_rename, hb => hb' : successor_rename,
    hi => hi' : property_rename, hs => hs' : successor_rename]
  apply Derives.impI
  apply Derives.impI
  exact step_point (ArithmeticContext.add (ArithmeticContext.add hA' _) _) _ _ _ _ _ _ _ (add (add hc' _) _) (add (add hw' _) _)
    (add (add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc ha)) _) _) (add (add hb' _) _)
    (add (add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hn)) _) _) (add (add hi' _) _) (add (add hs' _) _)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

model_theorem base ⟪additiveCancellation⟫ (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) :
    Derives Γ (OmegaInductionSyntax.base matrix (params3 w a b)) := by
  simp only [OmegaInductionSyntax.base, matrix_pred, paramsUp, params3_0, params3_1, params3_2]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hc => hc' : closed_rename, hw => hw' : omega_rename, hb => hb' : successor_rename]
  exact zero_property (ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) _) _ _ _ _ hc' hw' (carry ha) hb' zero

model_theorem step ⟪additiveCancellation⟫ (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) :
    Derives Γ (OmegaInductionSyntax.step matrix (params3 w a b) w) := by
  simp only [OmegaInductionSyntax.step, matrix_pred, paramsUp, params3_0, params3_1, params3_2]
  apply ArithmeticContext.successor_clause hA
  intro Δ frame carry member previous next
  move_facts carry with [hc => hc' : closed_rename, hw => hw' : omega_rename, hb => hb' : successor_rename]
  exact step_property frame _ _ _ _ _
    hc' hw' (carry ha) hb'
    member previous next

model_theorem all_shift {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b : Fin m)
    ⟪additiveRecursion⟫ (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc a.castSucc b.castSucc (Fin.last m)))) := by
  have hi := OmegaInduction.induction_on_omega matrix (params3 w a b) w hsep hw (base hA w a b hc hw ha hb) (step hA w a b hc hw ha hb)
  simpa only [OmegaInductionSyntax.holds, matrix_pred, paramsUp, params3_0, params3_1, params3_2] using hi

model_theorem shift_at {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a b n y z : Fin m)
    ⟪additiveRecursion⟫ (ha : Derives Γ (.mem a w)) (hb : Derives Γ (successor b a))
    (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (successor z y)) : Derives Γ (sum w b n z) := by
  exact property_at w a b n y z (omega_instance% hn from (all_shift hA w a b hc hsep hw ha hb) with [property_rename]) hy hz
end PPAC.Migration.Internal.NaturalAdditionShift
