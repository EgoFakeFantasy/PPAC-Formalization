import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.Internal.NaturalAdditionAlgebraLaws

/-! 内部自然数的加法不降界；顺序用真实相等或成员关系表达。 -/
namespace PPAC.Migration.Internal.NaturalAdditionBounds
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def below {m} (a y : Fin m) : Formula m := (Formula.equal a y).disj (.mem a y)
def property {m} (w a n : Fin m) : Formula m := .all
  ((sum w.castSucc a.castSucc n.castSucc (Fin.last m)).imp (below a.castSucc (Fin.last m)))
def matrix : Formula 3 := property 0 1 2

derive_rename below {m k} (a y : Fin m) (r : Fin m → Fin k) by rfl

derive_rename property {m k} (w a n) with r using
  [Formula.rename, sum_rename, below_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem property_at {m} {Γ : Context m} (w a n y : Fin m) (hi : Derives Γ (property w a n))
    (hy : Derives Γ (sum w a n y)) : Derives Γ (below a y) := by
  have hp := Derives.allE y hi
  have h : Derives Γ ((sum w a n y).imp (below a y)) := by
    simpa only [property, Formula.instantiate, Formula.rename, sum_rename, below_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp
  exact .impE h hy

theorem into_successor {m} {Γ : Context m} (a x y : Fin m) (hb : Derives Γ (below a x))
    (hy : Derives Γ (successor y x)) : Derives Γ (.mem a y) := by
  apply Derives.disjE hb
  · exact mem_subst (eq_symm (.hyp (Or.inl rfl))) (InsertLogic.new_member y x x (add hy _))
  · exact InsertLogic.old_member y x x a (add hy _) (.hyp (Or.inl rfl))

theorem zero_point {m} {Γ : Context m} (w a n y : Fin m) (hn : Derives Γ (empty n))
    (hy : Derives Γ (sum w a n y)) : Derives Γ (below a y) :=
  .disjL (eq_symm (NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w) w a n y hn hy))

theorem step_point {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a n)) (hs : Derives Γ (successor s n)) (hy : Derives Γ (sum w a s y)) : Derives Γ (below a y) := by
  have ht := NaturalAdditionCore.exists_sum hA w a n hc hw ha hn
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc a.castSucc n.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA T
  move_facts (under · T) with [hc => hcT : closed_rename, hw => hwT, hi => hiT : property_rename,
    hs => hsT : successor_rename, hy => hyT : sum_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hyt := NaturalAdditionLaws.successor_forward hAT _ _ _ _ _ _ hcT hwT (under ha T) (under hn T) hsT (.conjR hT) hyT
  have hlo := property_at _ _ _ _ hiT (.conjR hT)
  have hout : Derives Ξ (below a.castSucc y.castSucc) := .disjR (into_successor _ _ _ hlo hyt)
  simpa only [Formula.raise, below_rename] using hout

theorem zero_property {m} {Γ : Context m} (w a n : Fin m) (hn : Derives Γ (empty n)) : Derives Γ (property w a n) := by
  apply Derives.allI
  have hn' : Derives (Context.image Formula.raise Γ) (empty n.castSucc) := by simpa only [Formula.raise, empty_rename] using Derives.rename Fin.castSucc hn
  apply Derives.impI
  exact zero_point _ _ _ _ (add hn' _) (.hyp (Or.inl rfl))

theorem step_property {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hi : Derives Γ (property w a n)) (hs : Derives Γ (successor s n)) : Derives Γ (property w a s) := by
  open_universals 1 in Δ : Γ
  raise_facts 1 with [hc => hc' : closed_rename, hw => hw' : omega_rename, hi => hi' : property_rename,
    hs => hs' : successor_rename]
  apply Derives.impI
  exact step_point (ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) _) _ _ _ _ _ (add hc' _) (add hw' _)
    (add (Derives.rename Fin.castSucc ha) _) (add (Derives.rename Fin.castSucc hn) _) (add hi' _) (add hs' _) (.hyp (Or.inl rfl))

theorem base {m} {Γ : Context m} (w a : Fin m) : Derives Γ (OmegaInductionSyntax.base matrix (Source.SetLanguage.args2 w a)) := by
  simp only [OmegaInductionSyntax.base, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  exact OmegaInduction.zero_case fun _ zero => zero_property _ _ _ zero

theorem step {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) : Derives Γ (OmegaInductionSyntax.step matrix (Source.SetLanguage.args2 w a) w) := by
  simp only [OmegaInductionSyntax.step, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  apply ArithmeticContext.successor_clause hA
  intro Δ frame carry member previous next
  move_facts carry with [hc => hc' : closed_rename, hw => hw' : omega_rename]
  exact step_property frame _ _ _ _
    hc' hw' (carry ha)
    member previous next

model_theorem lower_bound {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    ⟪additiveRecursion⟫ (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w)) (hy : Derives Γ (sum w a n y)) : Derives Γ (below a y) := by
  have point : Derives Γ (property w a n) := by
    simpa only [matrix_pred, PairSyntax.args2_first, PairSyntax.args2_second] using
      OmegaInduction.induction_at hsep hw (base w a) (step hA w a hc hw ha) hn
  exact property_at w a n y point hy
end PPAC.Migration.Internal.NaturalAdditionBounds
