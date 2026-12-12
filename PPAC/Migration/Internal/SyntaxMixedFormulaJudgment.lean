import PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentState

/-! 原实际集合值上的MixedFormulaSubst判断及完整原前段上的精确查询双条件。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaJudgment
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaEvaluationSyntax SyntaxMixedFormulaJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem legal {m} {Γ : Context m} (w r s a b c d n q : Fin m)
    (hr : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (SyntaxMixedFormulaStateSyntax.legal w r s a b c d q) := by
  obtain_objects 1, B := body w r s a b c d n q in Δ : Γ
    via (eliminate_substituted w r s a b c d n q _ hr) recording hB
  exact of_eq (SyntaxMixedFormulaStateSyntax.legal_rename w r s a b c d q Fin.castSucc).symm
    (SyntaxMixedFormulaQuery.contains_legal _ _ _ _ _ _ _ _ _ (.conjR hB))

theorem target_type {m} {Γ : Context m} (w r s a b c d n q : Fin m)
    (hr : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (FormulaCodeSyntax.formulaCode w q c d) :=
  .conjR (legal w r s a b c d n q hr)

use_formula_proofs Judgment.at_value [SyntaxRenameEvaluationUnique => SyntaxMixedFormulaEvaluationUnique,
    SyntaxRenameGraphValues => SyntaxMixedFormulaGraphValues,
    SyntaxRenameJudgmentState => SyntaxMixedFormulaJudgmentState,
    SyntaxRenameRecursionSyntax => SyntaxMixedFormulaRecursionSyntax,
    eliminate_renamed => eliminate_substituted,
    intro_renamed => intro_substituted,
    renamed => substituted,
    renamed_rename => substituted_rename]
end PPAC.Migration.Internal.SyntaxMixedFormulaJudgment
