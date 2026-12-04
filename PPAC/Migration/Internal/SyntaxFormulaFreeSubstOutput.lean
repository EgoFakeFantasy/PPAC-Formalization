import PPAC.Migration.Internal.SyntaxFormulaFreeSubstSyntax

/-! 原项列表参数的公式free替换：精确输入/输出类型与全内部实际输出存在。 -/
namespace PPAC.Migration.Internal.SyntaxFormulaFreeSubstOutput
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxFormulaFreeSubstSyntax
open FormulaCodeSyntax (formulaCode formulaCode_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_substituted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (substituted w b a c L n q)) : Derives Γ (input w b a c L n) := by
  let H := body w b a c L n q
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_substituted w b a c L n q _ hq
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · H) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename]]
  have hi := SyntaxRenameOutput.input_of_renamed (SyntaxRenameBinders.zf_under_2 hZ H)
    _ _ _ _ _ _ _ _ _ hw2 (.conjR (.conjR hH))
  have hs := SyntaxFreeSubstCode.list_of_conversion _ _ _ _ _ (.conjL (.conjR hH))
  have ho : Derives Δ (raised_coords% input 2 (w b a c L n)) :=
    .conjI (.conjL hi) hs
  exact of_eq (by simp only [Formula.raise, input_rename]) ho

theorem target_type {m} {Γ : Context m} (w b a c L n q : Fin m)
    (hq : Derives Γ (substituted w b a c L n q)) : Derives Γ (formulaCode w q b c) := by
  let H := body w b a c L n q
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_substituted w b a c L n q _ hq
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  close_raised [formulaCode_rename] using SyntaxRenameJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR hH))
end PPAC.Migration.Internal.SyntaxFormulaFreeSubstOutput
