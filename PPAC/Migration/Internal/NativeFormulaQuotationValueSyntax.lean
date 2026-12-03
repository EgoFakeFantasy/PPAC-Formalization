import PPAC.Migration.Internal.NativeFormulaQuotationCorrespondence

/-! 原生全公式替换的实际联合输出：原数值判断、准确quotation和原目标FormulaCode同值成立。 -/
namespace PPAC.Migration.Internal.NativeFormulaQuotationValueSyntax
open Source SourceAlgebra SourceLogic NativeSubstitutionSyntax

def value {m} {sb sf tb tf : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm sb sf) (σ : Mapping sb tb tf) (τ : Mapping sf tb tf)
    (w R S a b c d n q : Fin m) : Formula m :=
  (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q).conj
    ((PureQuotationSyntax.formula (input.substituteMapped σ τ) w q).conj (FormulaCodeSyntax.formulaCode w q c d))

end PPAC.Migration.Internal.NativeFormulaQuotationValueSyntax
