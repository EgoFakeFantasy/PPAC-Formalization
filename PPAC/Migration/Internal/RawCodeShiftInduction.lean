import PPAC.Migration.Internal.RawCodeShiftStep

/-! 两条真实轨迹的同索引步关系覆盖全部内部ω；原Separation归纳实例实际消去。 -/
namespace PPAC.Migration.Internal.RawCodeShiftInduction
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeProjectionSyntax RawCodeShiftSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (head : Bool) (ρ : Fin 3 → Fin m)
    (hab : Derives Γ (step head (ρ 0) (ρ 1) (ρ 2))) :
    Derives Γ (OmegaInductionSyntax.base (RawCodeShiftSyntax.matrix head) ρ) := by
  simp only [OmegaInductionSyntax.base, RawCodeShiftSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hab => hab1 : step_rename]
  exact RawCodeShiftStep.coupled_empty head _ _ _ _ zero hab1

formula_proofs RawCodeShiftInduction.step {
theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.step (RawCodeShiftSyntax.matrix head) ρ (ρ 0)) := by
  simp only [OmegaInductionSyntax.step, RawCodeShiftSyntax.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2 : omega_rename]
  exact RawCodeShiftStep.coupled_successor frame head _ _ _ _ _ hw2
    member next previous
}

theorem all_coupled {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hab : Derives Γ (RawCodeProjectionSyntax.step head (ρ 0) (ρ 1) (ρ 2))) :
    Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp
      (coupled head (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (Fin.last m)))) := by
  have hi := ZFArithmetic.induction hZ _ _ _ hw (base head ρ hab) (step hZ head ρ hw)
  simpa only [OmegaInductionSyntax.holds, RawCodeShiftSyntax.matrix_pred, paramsUp] using hi

formula_proofs RawCodeShiftInduction.at_index {
theorem at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a b r : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) (hab : Derives Γ (RawCodeProjectionSyntax.step head w a b)) :
    Derives Γ (coupled head w a b r) := by
  have h0 : Source.SetLanguage.args3 w a b (0 : Fin 3) = w := rfl
  have h1 : Source.SetLanguage.args3 w a b (1 : Fin 3) = a := by
    change Fin.cases w (Source.SetLanguage.args2 a b) (Fin.succ (0 : Fin 2)) = a
    rw [Fin.cases_succ]
    rfl
  have h2 : Source.SetLanguage.args3 w a b (2 : Fin 3) = b := by
    change Fin.cases w (Source.SetLanguage.args2 a b) (Fin.succ (1 : Fin 2)) = b
    rw [Fin.cases_succ]
    change Fin.cases a (fun _ : Fin 1 => b) (Fin.succ (0 : Fin 1)) = b
    rw [Fin.cases_succ]
  have hw' : Derives Γ (omega (Source.SetLanguage.args3 w a b 0)) := by simpa only [h0] using hw
  have hab' : Derives Γ (RawCodeProjectionSyntax.step head (Source.SetLanguage.args3 w a b 0) (Source.SetLanguage.args3 w a b 1) (Source.SetLanguage.args3 w a b 2)) := by simpa only [h0, h1, h2] using hab
  have hall := all_coupled hZ head (Source.SetLanguage.args3 w a b) hw' hab'
  exact omega_instance% hr from hall with [coupled_rename, h0, h1, h2]
}
end PPAC.Migration.Internal.RawCodeShiftInduction
