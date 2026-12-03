import PPAC.Migration.Internal.ProjectCompilerAllTyping

/-! The actual compiler child-typing condition is derived from the object member induction hypothesis. -/
namespace PPAC.Migration.Internal.ProjectCompilerTypingQueries
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectCompilerTypingSyntax ProjectCompilerRecursiveSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem from_induction {m} {Γ : Context m} (w n z : Fin m)
    (hz : Derives Γ (empty z)) (hI : Derives Γ (allIH w n)) :
    Derives Γ (goodQueries codeMatrix (parameters w) w n z) := by
  assume_object [3] K : ProjectCompilerCaseSyntax.queried codeMatrix (parameters (old 3 w)) (old 3 n) (slot 3 0) (slot 3 1) (slot 3 2)
    in_context Δ := (raisedContext 3 Γ) with_fact hK
  move_facts (HornBinderRules.under_body 3 · K) with [hz => hz3 : empty_rename, hI => hI3 : allIH_rename]
  have hx := below_correct (old 3 w) (old 3 n) (slot 3 0) hI3 (.conjL hK)
  have hc := of_eq (codeMatrix_at (parameters (old 3 w)) (slot 3 0) (slot 3 1) (slot 3 2)) (.conjR hK)
  exact at_correct (old 3 w) (slot 3 0) (slot 3 1) (slot 3 2) (old 3 z) hx hz3 hc

end PPAC.Migration.Internal.ProjectCompilerTypingQueries
