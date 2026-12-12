import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.SyntaxMixedFormulaJudgment

/-! 混合公式判断从实际求值/分离状态恢复准确源与目标类型；不据此宣称每个合法源有唯一输出。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentTyping
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def input {m} (w r s a b c d n : Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termLists w a b c d r s).conj (FormulaCodeSyntax.formulaCode w n a b)

theorem source_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (substituted w r s a b c d n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w n a b) := by
  have hn := Derives.conjL hr
  obtain_zf hZ ⟨x, hB⟩ from (Derives.conjR hr) lifting [w r s a b c d n q] keeping [hw, hn]
  have hc := Derives.conjR hB
  obtain_zf hZ ⟨f, hH⟩ from (SyntaxMixedFormulaHistory.from_value hZ w n x
    (NaturalOrderBasic.ordinal hZ w n hw hn) (.conjL hB))
    lifting [w r s a b c d n q x] keeping [hw, hc]
  have hs := SyntaxMixedFormulaJudgmentState.contains_content hZ w n f x r s a b c d q hw (.conjR hH) hc
  close_raised [FormulaCodeSyntax.formulaCode_rename] from Derives.conjL hs

theorem input_of_substituted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (input w r s a b c d n) :=
  .conjI (.conjL (SyntaxMixedFormulaJudgment.legal w r s a b c d n q hr)) (source_type hZ w r s a b c d n q hw hr)

end PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentTyping
