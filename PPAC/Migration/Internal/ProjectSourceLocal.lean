import PPAC.Migration.Internal.ProjectSourceLocalSyntax

/-! 完整Project十二构造局部判据保留全部内部上下文守卫和真实自然码范围。 -/
namespace PPAC.Migration.Internal.ProjectSourceLocal
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax ProjectSourceLocalSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem context {m} {Γ : Context m} (w b f h n : Fin m)
    (ht : Derives Γ (localType w b f h n)) : Derives Γ (contexts w b f) := by
  apply Derives.disjE ht
  · exact ProjectSourceAtoms.context w b f n (.hyp (Or.inl rfl))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .conjL (.hyp (Or.inl rfl))
    · apply Derives.disjE (.hyp (Or.inl rfl))
      · exact .conjL (.hyp (Or.inl rfl))
      · apply Derives.disjE (.hyp (Or.inl rfl))
        · exact .conjL (.hyp (Or.inl rfl))
        · apply Derives.disjE (.hyp (Or.inl rfl))
          · exact .conjL (.hyp (Or.inl rfl))
          · apply Derives.disjE (.hyp (Or.inl rfl))
            · exact .conjL (.hyp (Or.inl rfl))
            · apply Derives.disjE (.hyp (Or.inl rfl))
              · exact .conjL (.hyp (Or.inl rfl))
              · exact .conjL (.hyp (Or.inl rfl))
end PPAC.Migration.Internal.ProjectSourceLocal
