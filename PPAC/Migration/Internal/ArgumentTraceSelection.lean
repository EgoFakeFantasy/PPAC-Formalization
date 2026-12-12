import PPAC.Migration.Internal.OriginalArgumentsConsApplication

/-! The two selected rules for an argument row are Nil and Cons. -/
namespace PPAC.Migration.Internal.OriginalArgumentsTraceEquation
open Source SourceAlgebra SourceLogic
open YesMetaZFC.Automation.ObjectSyntaxTransform (nilArguments consArguments)

theorem selected_iff {m} {Γ : Context m} (w r V : Fin m) :
    Derives Γ ((HornStepSyntax.step OriginalArgumentsClasses.selected w r V).iff
      ((HornApplicationSyntax.application nilArguments w r V).disj (HornApplicationSyntax.application consArguments w r V))) := by
  apply Derives.conjImpI
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .disjL (.hyp (Or.inl rfl))
    · apply Derives.disjE (.hyp (Or.inl rfl))
      · exact .disjR (.hyp (Or.inl rfl))
      · exact .botE (.hyp (Or.inl rfl))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .disjL (.hyp (Or.inl rfl))
    · exact .disjR (.disjL (.hyp (Or.inl rfl)))

end PPAC.Migration.Internal.OriginalArgumentsTraceEquation
