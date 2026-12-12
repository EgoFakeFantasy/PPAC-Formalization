import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.SyntaxFormulaLocalSyntax

/-! 完整11构造局部判据保留全部内部上下文守卫和真实自然码范围。 -/
namespace PPAC.Migration.Internal.SyntaxFormulaLocal
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax SyntaxFormulaLocalSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs SyntaxFormulaLocal.context {
theorem context {m} {Γ : Context m} (w b f h n : Fin m)
    (ht : Derives Γ (localType w b f h n)) : Derives Γ (contexts w b f) := by
  apply Derives.disjE ht
  · exact SyntaxAtomCases.context w b f n (.hyp (Or.inl rfl))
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
}
end PPAC.Migration.Internal.SyntaxFormulaLocal
