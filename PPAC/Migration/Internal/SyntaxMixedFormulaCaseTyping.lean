import PPAC.Migration.Internal.SyntaxMixedFormulaBranchIntro

/-! 原混合替换分支在所有内部候选上保持目标 FormulaCode，供精确已知构造律反向接入。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaCaseTyping
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem target_contexts {m} {Γ : Context m} (w R S a b c d n : Fin m)
    (hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n)) : Derives Γ (SyntaxTermSyntax.contexts w c d) := by
  exact .conjL (.conjR (.conjL (.conjR hi)))

use_formula_proofs CaseTyping.nullary [SyntaxRenameAtomSyntax => SyntaxMixedFormulaAtomSyntax,
    SyntaxRenameCheckUnique => SyntaxMixedFormulaCheckUnique,
    SyntaxRenameJudgment => SyntaxMixedFormulaJudgment,
    SyntaxRenameLogicalConstruct => SyntaxMixedFormulaLogicalConstruct,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax,
    SyntaxRenameTermTyping.target_term => SyntaxCodedMixedTermTyping.target_type]

model_theorem selected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11)
    (w R S a b c d n q : Fin m) ⟪mixedFormulaQuotationInput⟫
    (hb : Derives Γ (SyntaxMixedFormulaTagCases.tagBranch kind w R S a b c d n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w q c d) := by
  have hctx := target_contexts w R S a b c d n hi
  have hk : kind = (0 : Fin 11) ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 ∨ kind = 8 ∨ kind = 9 ∨ kind = 10 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nullary hZ false w a b c d n q hw hb
  · exact nullary hZ true w a b c d n q hw hb
  · exact membership hZ w R S a b c d n q hw hb
  · exact equality hZ w R S a b c d n q hw hb
  · exact single hZ 4 false (Or.inl ⟨rfl, rfl⟩) w R S a b c d n q hw hctx hb
  · exact binary hZ 0 w R S a b c d n q hw hctx hb
  · exact binary hZ 1 w R S a b c d n q hw hctx hb
  · exact binary hZ 2 w R S a b c d n q hw hctx hb
  · exact binary hZ 3 w R S a b c d n q hw hctx hb
  · exact single hZ 9 true (Or.inr (Or.inl ⟨rfl, rfl⟩)) w R S a b c d n q hw hctx hb
  · exact single hZ 10 true (Or.inr (Or.inr ⟨rfl, rfl⟩)) w R S a b c d n q hw hctx hb
end PPAC.Migration.Internal.SyntaxMixedFormulaCaseTyping
