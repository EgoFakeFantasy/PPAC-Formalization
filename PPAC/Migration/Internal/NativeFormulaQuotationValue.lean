import PPAC.Migration.Internal.NativeFormulaQuotationValueSyntax

/-! 原生公式替换实际取得同值quotation/类型，且唯一性比较全部内部原替换候选。 -/
namespace PPAC.Migration.Internal.NativeFormulaQuotationValue
open Source SourceAlgebra SourceLogic OmegaSyntax NativeSubstitutionSyntax NativeFormulaQuotationValueSyntax

theorem at_candidate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {sb sf tb tf : PureSyntaxQuotation.Ctx}
    (input : PureSyntaxQuotation.Fm sb sf) (σ : Mapping sb tb tf) (τ : Mapping sf tb tf) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral sb.length a))
    (hb : Derives Γ (SyntaxNumeralSyntax.numeral sf.length b))
    (hc : Derives Γ (SyntaxNumeralSyntax.numeral tb.length c))
    (hd : Derives Γ (SyntaxNumeralSyntax.numeral tf.length d))
    (he : Derives Γ (environment σ τ w a b c d R S))
    (hn : Derives Γ (PureQuotationSyntax.formula input w n))
    (hq : Derives Γ (PureQuotationSyntax.formula (input.substituteMapped σ τ) w q)) :
    Derives Γ (value input σ τ w R S a b c d n q) := by
  have hs := NativeFormulaQuotationConstruct.construct hZ input σ τ w R S a b c d n q hw ha hb hc hd he hn hq
  exact .conjI hs (.conjI hq (SyntaxMixedFormulaJudgment.target_type w R S a b c d n q hs))

end PPAC.Migration.Internal.NativeFormulaQuotationValue
