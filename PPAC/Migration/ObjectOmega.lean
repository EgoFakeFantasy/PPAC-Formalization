import PPAC.Migration.OmegaInduction

/-! 实际最小归纳集ω的存在、唯一性和完整对象成员刻画。 -/
namespace PPAC.Migration.ObjectOmega
open Source SourceAlgebra SourceLogic OmegaSyntax

def assumptions : Theory := fun q => q = Source.SetLanguage.infinity ∨
  q = Source.SetLanguage.extensionality ∨ q = Source.SetLanguage.separation matrix

theorem source_existence : Derives (assumptions.at 0) omegaExists := by
  have he := OmegaExistence.exists_omega (Γ := assumptions.at 0)
    (Derives.hyp ⟨_, Or.inl rfl, rfl⟩) (Derives.hyp ⟨_, Or.inr (Or.inl rfl), rfl⟩)
    (Derives.hyp ⟨_, Or.inr (Or.inr rfl), rfl⟩)
  have hId : (Fin.elim0 : Fin 0 → Fin 0) = id := by funext i; exact Fin.elim0 i
  simpa only [hId, Reverse.source_rename_id] using he

theorem source_ZF_replay {p : Source.Sentence} (h : Derives (assumptions.at 0) p) :
    Derives (Source.SetLanguage.ZF.at 0) p := by
  refine Derives.weaken ?_ h
  rintro q ⟨r, hr, rfl⟩
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, Source.SetLanguage.IsZFAxiom.infinity, rfl⟩
  · exact ⟨_, Source.SetLanguage.IsZFAxiom.extensionality, rfl⟩
  · exact ⟨_, Source.SetLanguage.IsZFAxiom.separation matrix, rfl⟩

theorem native_replay {free : Syntax.Ctx}
    {Γ : YesMetaZFC.Logic.FirstOrder.Context YesMetaZFC.SetTheory.PureSetLanguage free} {p : Syntax.Fm [] free}
    (h : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) Γ p) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF Γ p := by
  apply YesMetaZFC.Logic.FirstOrder.Derives.theory_cut (hFormula := h)
  rintro q ⟨r, hr, rfl⟩
  rcases hr with rfl | rfl | rfl
  · exact ZFEquivalence.source_infinity
  · exact ZFEquivalence.source_extensionality
  · exact SeparationSyntax.source_separation matrix

theorem existence_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives
    (TheoryTransport.theory assumptions) [] (Translation.sentence omegaExists) := TheoryTransport.sentence source_existence

theorem source_ZF_existence : Derives (Source.SetLanguage.ZF.at 0) omegaExists := source_ZF_replay source_existence

theorem native_existence : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence omegaExists) :=
  native_replay existence_kernel_certificate
end PPAC.Migration.ObjectOmega
