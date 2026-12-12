import PPAC.Migration.Internal.ProofTreeRowLocalSyntax

/-! 原十二分支的带局部测试闭轨迹；全部轨迹为对象ω子集，不假设外部有限或标准ω。 -/
namespace PPAC.Migration.Internal.ProofTreeTraceSyntax
open Source SourceAlgebra SourceLogic HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation

source_relation step {m l} (test : Formula 1) (w r R : Fin m) via ρ :=
  (HornStepSyntax.step ObjectProofTree.rules w r R).conj (ProofTreeRowLocalSyntax.localCondition test w r)
  naturality_by simp only [step, Formula.rename, HornStepSyntax.step_rename, ProofTreeRowLocalSyntax.localCondition_rename]

source_relation closed {m l} (test : Formula 1) (w R : Fin m) via ρ := ⟪∀ x, (x ∈ R → step(test, w, x, R))⟫

source_relation witness {m l} (test : Formula 1) (w r R : Fin m) via ρ :=
  ⟪RestrictionSyntax.subset(R, w) ∧ (r ∈ R ∧ closed(test, w, R))⟫

source_relation condition {m l} (test : Formula 1) (w r : Fin m) via ρ := ⟪∃ x, witness(test, w, r, x)⟫

theorem closed_at {m} {Γ : Context m} (test : Formula 1) (w R r : Fin m) (hc : Derives Γ (closed test w R)) (hm : Derives Γ (.mem r R)) :
    Derives Γ (step test w r R) := by
  have hh : Derives Γ ((Formula.mem r R).imp (step test w r R)) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE r hc)
  exact .impE hh hm

theorem intro_condition {m} {Γ : Context m} (test : Formula 1) (w r R : Fin m) (hv : Derives Γ (witness test w r R)) : Derives Γ (condition test w r) := by
  apply Derives.exI R
  exact of_eq (by simp only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hv

end PPAC.Migration.Internal.ProofTreeTraceSyntax
