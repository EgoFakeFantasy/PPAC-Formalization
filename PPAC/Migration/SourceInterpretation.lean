import PPAC.Migration.HenkinRebase

namespace PPAC.Migration.SourceInterpretation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal Source
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct

variable {A : Type} (E : A → A → Prop)
abbrev valuation {n} (v : Fin n → A) : Context n := Formula.Realize E v

private theorem at_raise {n} (v : Fin n → A) (a : A) (p : Source.Formula n) :
    Formula.Realize E (Fin.lastCases a v) p.raise ↔ Formula.Realize E v p := by
  simp only [Formula.raise,DefinableMinimaChoice.realize_rename,Fin.lastCases_castSucc]

private theorem at_instance {n} (v : Fin n → A) (i : Fin n) (p : Source.Formula (n+1)) :
    Formula.Realize E v (p.instantiate i) ↔ Formula.Realize E (Fin.lastCases (v i) v) p := by
  rw [Formula.instantiate,DefinableMinimaChoice.realize_rename]
  have eq : (fun j => v (Fin.lastCases i id j)) = Fin.lastCases (motive := fun _ => A) (v i) v := by
    funext j
    exact Fin.lastCases (by simp) (fun k => by simp) j
  rw [eq]

private theorem add_at {n} {Γ : Context n} {v : Fin n → A} {p : Source.Formula n}
    (env : ∀ q, Γ q → Formula.Realize E v q) (hp : Formula.Realize E v p) :
    ∀ q, Context.add p Γ q → Formula.Realize E v q := by
  rintro q (rfl | h)
  · exact hp
  · exact env q h

private theorem raise_at {n} {Γ : Context n} {v : Fin n → A} (a : A)
    (env : ∀ q, Γ q → Formula.Realize E v q) :
    ∀ q, Context.image Formula.raise Γ q → Formula.Realize E (Fin.lastCases a v) q := by
  rintro q ⟨p,hp,rfl⟩
  exact (at_raise E v a p).mpr (env p hp)

/-- Interpret the original contextual rules at the actual assignment.
Quantifier rules extend the assignment by an arbitrary ambient element. -/
theorem sound {n} {Γ : Context n} {p : Source.Formula n} (d : Source.Derives Γ p)
    (v : Fin n → A) (env : ∀ q, Γ q → Formula.Realize E v q) : Formula.Realize E v p := by
  classical
  induction d with
  | hyp h => exact env _ h
  | weaken sub _ ih => exact ih v (fun q h => env q (sub q h))
  | impI _ ih => exact fun h => ih v (add_at E env h)
  | impE _ _ hi hp => exact hi v env (hp v env)
  | botE _ ih => exact False.elim (ih v env)
  | classical _ ih => exact Classical.byContradiction (fun h => ih v (add_at E env h))
  | conjI _ _ hp hq => exact ⟨hp v env,hq v env⟩
  | conjL _ ih => exact (ih v env).1
  | conjR _ ih => exact (ih v env).2
  | disjL _ ih => exact Or.inl (ih v env)
  | disjR _ ih => exact Or.inr (ih v env)
  | disjE _ _ _ h hl hr =>
    exact (h v env).elim (fun hp => hl v (add_at E env hp)) (fun hq => hr v (add_at E env hq))
  | allI _ ih => exact fun a => ih _ (raise_at E a env)
  | allE t _ ih => exact (at_instance E v t _).mpr (ih v env (v t))
  | exI t _ ih => exact ⟨v t,(at_instance E v t _).mp (ih v env)⟩
  | exE _ _ he ih =>
    obtain ⟨a,h⟩ := he v env
    exact (at_raise E v a _).mp (ih _ (add_at E (raise_at E a env) h))
  | eqRefl _ => rfl
  | eqSubst p _ _ he ih =>
    apply (at_instance E v _ p).mpr
    rw [← show v _ = v _ from he v env]
    exact (at_instance E v _ p).mp (ih v env)
  | rename r _ ih =>
    apply (DefinableMinimaChoice.realize_rename E _ r v).mpr
    exact ih _ (fun q h => (DefinableMinimaChoice.realize_rename E q r v).mp (env _ ⟨q,h,rfl⟩))

variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M

include hM in
theorem zf {n} (v : Fin n → (V).Domain) : ZFContext.Evidence (valuation (V).mem v) := by
  intro q ax
  exact HenkinRebase.source_at hM q (SourceAlgebra.close_derives (.hyp ax)) v

theorem read {n} (v : Fin n → (V).Domain) {q : Source.Formula n}
    (d : Source.Derives (valuation (V).mem v) q) : Source.Formula.Realize (V).mem v q := sound _ d v (fun _ h => h)

/-- Read the three membership facts in the guards of a typed source formula. -/
theorem read_formula_guards {m} (v : Fin m → (V).Domain) {w n b f : Fin m}
    (ht : Source.Derives (valuation (V).mem v) (FormulaCodeSyntax.formulaCode w n b f)) :
    (V).mem (v n) (v w) ∧ (V).mem (v b) (v w) ∧ (V).mem (v f) (v w) :=
  read v (FormulaCodeProperties.guards w n b f ht)

theorem typed_guards {w b f n} (ht : HenkinRebase.Typed (M := M) w b f n) :
    (V).mem n w ∧ (V).mem b w ∧ (V).mem f w := by
  let v : Fin 4 → (V).Domain := Fin.cases w (Fin.cases b (Fin.cases f (Fin.cases n Fin.elim0)))
  exact read_formula_guards v (w := 0) (n := 3) (b := 1) (f := 2) (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr ht))

end PPAC.Migration.SourceInterpretation
