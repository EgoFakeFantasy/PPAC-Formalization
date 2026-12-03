import PPAC.Migration.Internal.ProjectSourceAtomSyntax

/-! Source atomic guards and natural range do not use target FormulaCode or compilation. -/
namespace PPAC.Migration.Internal.ProjectSourceAtoms
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectSourceAtomSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem context {m} {Γ : Context m} (w b f n : Fin m) (hi : Derives Γ (atomic w b f n)) :
    Derives Γ (SyntaxTermSyntax.contexts w b f) := by
  apply Derives.disjE hi
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .conjL (.hyp (Or.inl rfl))
    · exact .conjL (.hyp (Or.inl rfl))
  · exact .conjL (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.ProjectSourceAtoms
