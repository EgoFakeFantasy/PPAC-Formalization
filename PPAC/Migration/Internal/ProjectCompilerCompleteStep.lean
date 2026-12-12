import PPAC.Migration.Internal.ProjectCompilerCompleteCases

/-! Actual source-code completeness for one object member-induction step. -/
namespace PPAC.Migration.Internal.ProjectCompilerCompleteStep
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectCompilerCompleteSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem output_from_induction {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n b f z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hI : Derives Γ (allIH w n))
    (hc : Derives Γ (ProjectSourceCodeSyntax.sourceCode w n b f)) : Derives Γ (existsOutput w n b) := by
  have hr := Derives.impE (.conjL (ProjectSourceCodeRecursive.recursive_iff hZ w n b f hw)) hc
  exact ProjectCompilerCompleteCases.all_cases hZ w n b f z hw hz hI (.conjR hr)

use_formula_proofs ProjectCompilerTypingStep.from_induction []

end PPAC.Migration.Internal.ProjectCompilerCompleteStep
