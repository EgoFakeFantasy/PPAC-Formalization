import PPAC.Migration.Internal.FormulaCodeCriterionTransfer

/-! 公式码的全候选守卫、非法根/上下文拒绝和实际ω独立性。 -/
namespace PPAC.Migration.Internal.FormulaCodeProperties
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax FormulaCodeSyntax

theorem guards {m} {Γ : Context m} (w n b f : Fin m) (ht : Derives Γ (formulaCode w n b f)) :
    Derives Γ ((Formula.mem n w).conj (contexts w b f)) := by
  apply eliminate_code w n b f _ ht
  have hB : Derives (Context.add (body w n b f)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) (body w n b f) := .hyp (Or.inl rfl)
  exact .conjI (.conjL (.conjR hB)) (.conjL (.conjR (.conjR hB)))
end PPAC.Migration.Internal.FormulaCodeProperties
