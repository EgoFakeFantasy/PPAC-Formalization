import PPAC.Migration.Internal.ZFContext
import PPAC.Migration.SourceQuantifiers

/-! Proof rules for membership induction with an explicit source matrix and parameter assignment. -/
namespace PPAC.Migration.Internal.BoundedInductionRules
open Source SourceAlgebra SourceLogic

/-- Build the object induction step in its eigenvariable context. -/
theorem step {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {M I P : Formula (m+1)}
    (point : ∀ {Δ : Context (m+1)}, ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename Fin.castSucc)) →
      Derives Δ M → Derives Δ I → Derives Δ P) : Derives Γ (.all (M.imp (I.imp P))) := by
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  exact point (ZFContext.add (ZFContext.under zf M) I) (fun h => add (under h M) I)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

/-- The point lemmas typically consume both membership guards together. -/
theorem join_guards {m} {Γ : Context m} {M N P : Formula (m+1)}
    (h : Derives Γ (.all (M.imp (N.imp P)))) : Derives Γ (.all ((M.conj N).imp P)) := by
  apply Derives.allI
  apply Derives.impI
  have rules := SourceQuantifiers.all_newest (Derives.rename Fin.castSucc h)
  have guards : Derives (Context.add (M.conj N) (Context.image Formula.raise Γ)) (M.conj N) := .hyp (Or.inl rfl)
  exact .impE (.impE (add rules _) (.conjL guards)) (.conjR guards)

theorem close {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {p : Formula (k+1)} {ρ : Fin k → Fin m} {a : Fin m}
    (progress : Derives Γ (BoundedInduction.progressive p ρ a)) :
    Derives Γ (BoundedInduction.holds p ρ a) :=
  BoundedInduction.induction_on_set p ρ a (ZFContext.separation zf p.neg)
    (ZFContext.arithmetic zf).base.foundation progress

theorem member {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {p : Formula (k+1)} {ρ : Fin k → Fin m} {a x : Fin m}
    (progress : Derives Γ (BoundedInduction.progressive p ρ a)) (hx : Derives Γ (.mem x a)) :
    Derives Γ (MinimalPredicates.pred p ρ x) := by
  have point : Derives Γ ((Formula.mem x a).imp (MinimalPredicates.pred p ρ x)) := by
    simpa only [Formula.instantiate, Formula.rename, MinimalPredicates.pred_rename,
      ReplacementPredicates.paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      using Derives.allE x (close zf progress)
  exact .impE point hx

end PPAC.Migration.Internal.BoundedInductionRules
