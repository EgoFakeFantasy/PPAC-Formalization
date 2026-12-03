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
  have hr := OmegaInductionCut.holds_from_separated p (paramsUp ρ) w.castSucc (Fin.last m) hwS hS hbS htS
  simpa only [Formula.raise, holds_rename] using hr
end PPAC.Migration.OmegaInduction
