import PPAC.Migration.OmegaExistence

/-! 最小归纳集在对象理论内唯一。 -/
namespace PPAC.Migration.OmegaAlgebra
open Source SourceAlgebra SourceLogic PairSyntax OmegaSyntax RestrictionSyntax

theorem subset_antisymm {m} {Γ : Context m} (w v : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hw : Derives Γ (subset w v)) (hv : Derives Γ (subset v w)) : Derives Γ (.equal w v) := by
  apply Derives.impE (extensionality_instance w v he)
  apply Derives.allI
  have hw' : Derives (Context.image Formula.raise Γ) (subset w.castSucc v.castSucc) := by
    simpa only [Formula.raise, subset_rename] using Derives.rename Fin.castSucc hw
  have hv' : Derives (Context.image Formula.raise Γ) (subset v.castSucc w.castSucc) := by
    simpa only [Formula.raise, subset_rename] using Derives.rename Fin.castSucc hv
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (subset_at w.castSucc v.castSucc (Fin.last m) (add hw' _)) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact .impE (subset_at v.castSucc w.castSucc (Fin.last m) (add hv' _)) (.hyp (Or.inl rfl))

theorem unique {m} {Γ : Context m} (w v : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hw : Derives Γ (omega w)) (hv : Derives Γ (omega v)) : Derives Γ (.equal w v) :=
  subset_antisymm w v he (.impE (omega_at w v hw) (.conjL hv)) (.impE (omega_at v w hv) (.conjL hw))
end PPAC.Migration.OmegaAlgebra
