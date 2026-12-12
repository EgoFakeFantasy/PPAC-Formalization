import PPAC.Migration.Internal.SyntaxMixedFormulaOutputSyntax

/-! 实际MixedFormulaSubst输出纤维的原核类型/存在消去接口；不把合同当总性结论。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOutput
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaJudgmentSyntax SyntaxMixedFormulaOutputSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_substituted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (input w r s a b c d n) := by
  have hl := SyntaxMixedFormulaJudgment.legal w r s a b c d n q hr
  exact .conjI (SyntaxMixedFormulaRecursive.source_type hZ w r s a b c d n q hw hr) (.conjL hl)

use_formula_proofs Output.output_natural [SyntaxRenameJudgment => SyntaxMixedFormulaJudgment,
    renamed => substituted]
end PPAC.Migration.Internal.SyntaxMixedFormulaOutput
