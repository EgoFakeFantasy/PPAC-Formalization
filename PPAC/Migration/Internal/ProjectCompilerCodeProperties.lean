import PPAC.Migration.Internal.ProjectCompilerCodeCarrier

/-! Typing guards extracted from the compiler code relation. -/
namespace PPAC.Migration.Internal.ProjectCompilerCodeProperties
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax ProjectCompilerCodeSyntax

theorem guards {m} {Γ : Context m} (w n b f : Fin m) (ht : Derives Γ (compiled w n b f)) :
    Derives Γ ((Formula.mem n w).conj (contexts w b f)) := by
  apply eliminate_code w n b f _ ht
  have hB : Derives (Context.add (body w n b f)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) (body w n b f) := .hyp (Or.inl rfl)
  exact .conjI (.conjL (.conjR hB)) (.conjL (.conjR (.conjR hB)))
end PPAC.Migration.Internal.ProjectCompilerCodeProperties
