import PPAC.Migration.OrdinalComparison

/-! 原对象序数的初段、任意两序数比较和三歧闭句；实际原Hilbert核证书。 -/
namespace PPAC.Migration.ObjectOrdinalComparison
open Source SourceAlgebra SourceLogic OrdinalSyntax OrdinalDifference RestrictionSyntax

def assumptions : Theory := fun q => q = Source.SetLanguage.extensionality ∨
  q = Source.SetLanguage.foundation ∨ q = Source.SetLanguage.separation outsideMatrix

def comparisonSentence : Source.Sentence := ((ordinal (0 : Fin 2)).imp
  ((ordinal 1).imp (OrdinalComparison.comparison 0 1))).close

theorem ext_at (m : Nat) : Derives (assumptions.at m) (Source.SetLanguage.extensionality.rename Fin.elim0) :=
  .hyp ⟨_, Or.inl rfl, rfl⟩

theorem foundation_at (m : Nat) : Derives (assumptions.at m) (Source.SetLanguage.foundation.rename Fin.elim0) :=
  .hyp ⟨_, Or.inr (Or.inl rfl), rfl⟩

theorem separation_at (m : Nat) : Derives (assumptions.at m) ((Source.SetLanguage.separation outsideMatrix).rename Fin.elim0) :=
  .hyp ⟨_, Or.inr (Or.inr rfl), rfl⟩

theorem source_comparison : Derives (assumptions.at 0) comparisonSentence := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact OrdinalComparison.compare 0 1
    (add (add (ext_at 2) _) _) (add (add (foundation_at 2) _) _) (add (add (separation_at 2) _) _)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem native_replay {free : Syntax.Ctx}
    {Γ : YesMetaZFC.Logic.FirstOrder.Context YesMetaZFC.SetTheory.PureSetLanguage free} {p : Syntax.Fm [] free}
    (h : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) Γ p) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF Γ p := by
  apply YesMetaZFC.Logic.FirstOrder.Derives.theory_cut (hFormula := h)
  rintro q ⟨_, hr, rfl⟩
  rcases hr with rfl | rfl | rfl
  · exact ZFEquivalence.source_extensionality
  · exact ZFEquivalence.source_foundation
  · exact SeparationSyntax.source_separation outsideMatrix

theorem comparison_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) []
    (Translation.sentence comparisonSentence) := TheoryTransport.sentence source_comparison

theorem native_comparison : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence comparisonSentence) :=
  native_replay comparison_kernel_certificate
end PPAC.Migration.ObjectOrdinalComparison
