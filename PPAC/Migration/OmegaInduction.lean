import PPAC.Migration.OmegaInductionCut

/-! 完整对象ω归纳模式：任意参数与任意公式的每个实例有正式推导。 -/
namespace PPAC.Migration.OmegaInduction
open Source SourceAlgebra SourceLogic OmegaSyntax MinimalPredicates OmegaInductionSyntax
open ReplacementPredicates (paramsUp)

theorem induction_on_omega {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m) (w : Fin m)
    (hs : Derives Γ ((Source.SetLanguage.separation p).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (hb : Derives Γ (base p ρ)) (ht : Derives Γ (step p ρ w)) :
    Derives Γ (holds p ρ w) := by
  have he := MinimalInstances.separation_instance p ρ w hs
  obtain_object [change] S := separated p (paramsUp ρ) w.castSucc (Fin.last m) from he in Γs : Γ
  move_facts (under · S) with [hw => hwS, hb => hbS : base_rename, ht => htS : step_rename]
  have hS : Derives Γs S := .hyp (Or.inl rfl)
  close_raised [holds_rename] from OmegaInductionCut.holds_from_separated p (paramsUp ρ) w.castSucc (Fin.last m) hwS hS hbS htS

/-- Introduce the zero case using the fresh internal object and its emptiness proof. -/
theorem zero_case {m} {Γ : Context m} {P : Formula (m+1)}
    (point :
      let z := Fin.last m
      let Δ := Context.add (empty z) (Context.image Formula.raise Γ)
      (∀ {F : Formula m}, Derives Γ F → Derives Δ F.raise) → Derives Δ (empty z) → Derives Δ P) :
    Derives Γ (.all ((empty (Fin.last m)).imp P)) :=
  .allI (.impI (point (fun h => under h _) (.hyp (Or.inl rfl))))

/-- Apply a bounded universal in its own object context to the supplied member. -/
theorem member_of_all {m} {Γ : Context m} {w x : Fin m} {P : Formula (m+1)}
    (all : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp P)))
    (hx : Derives Γ (.mem x w)) : Derives Γ (P.instantiate x) := by
  have point : Derives Γ ((Formula.mem x w).imp (P.instantiate x)) := by
    simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      using Derives.allE x all
  exact .impE point hx

/-- Zero and successor establish the given matrix at any member of the same internal ω.
    Only separation for that matrix and the original ω witness are used. -/
theorem induction_at {n m} {Γ : Context m} {p : Formula (n+1)} {ρ : Fin n → Fin m} {w x : Fin m}
    (hs : Derives Γ ((Source.SetLanguage.separation p).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (base : Derives Γ (OmegaInductionSyntax.base p ρ))
    (step : Derives Γ (OmegaInductionSyntax.step p ρ w)) (hx : Derives Γ (.mem x w)) :
    Derives Γ (pred p ρ x) := by
  simpa only [Formula.instantiate, pred_rename, paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    using member_of_all (induction_on_omega p ρ w hs hw base step) hx

open Lean

/-- Instantiate a named induction conclusion using only the predicate's supplied renaming laws. -/
macro "omega_instance% " hx:term:max &"from" hall:term:max &"with" "[" rules:ident,* "]" : term => do
  let lemmas ← rules.getElems.mapM fun rule => do
    let name : Term := ⟨rule.raw⟩
    `(Parser.Tactic.simpLemma| $name:term)
  `(by simpa only [Source.Formula.instantiate, Source.Formula.rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq, $lemmas,*] using (OmegaInduction.member_of_all $hall $hx))

end PPAC.Migration.OmegaInduction
