import PPAC.Migration.Internal.NativeTopQuotationValueSyntax

/-! 首槽实际输出同时具有原操作、准确quotation及类型；唯一性比较全部原首槽候选。 -/
namespace PPAC.Migration.Internal.NativeTopQuotationValue
open Source SourceAlgebra SourceLogic OmegaSyntax NativeTopQuotationValueSyntax

theorem instantiate_at_candidate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {bound free : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm (YesMetaZFC.SetTheory.SetSort.set :: bound) free) (replacement : PureSyntaxQuotation.Tm bound free)
    (w a b A t n q : Fin m)
    (hw : Derives Γ (omega w))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral bound.length a))
    (hb : Derives Γ (SyntaxNumeralSyntax.numeral free.length b))
    (ht : Derives Γ (PureQuotationSyntax.term replacement w t))
    (hn : Derives Γ (PureQuotationSyntax.formula input w n))
    (hA : Derives Γ (successor A a))
    (hq : Derives Γ (PureQuotationSyntax.formula (input.instantiateTop replacement) w q)) :
    Derives Γ (instantiateValue input replacement w a b A t n q) := by
  have hiff := NativeTopQuotationCorrespondence.instantiate_iff hZ input replacement w a b A t n q hw ha hb ht hn hA
  have hjud := Derives.impE (.conjR hiff) hq
  exact .conjI hjud (.conjI hq (SyntaxTopFormulaTyping.instantiate_target_type w a b A t n q hjud))

theorem abstract_at_candidate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {bound free : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm bound (YesMetaZFC.SetTheory.SetSort.set :: free))
    (w a b A B n q : Fin m)
    (hw : Derives Γ (omega w))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral bound.length a))
    (hb : Derives Γ (SyntaxNumeralSyntax.numeral free.length b))
    (hn : Derives Γ (PureQuotationSyntax.formula input w n))
    (hA : Derives Γ (successor A a))
    (hB : Derives Γ (successor B b))
    (hq : Derives Γ (PureQuotationSyntax.formula (input.abstractFreeTop) w q)) :
    Derives Γ (abstractValue input w a b A B n q) := by
  have hiff := NativeTopQuotationCorrespondence.abstract_iff hZ input w a b A B n q hw ha hb hn hA hB
  have hjud := Derives.impE (.conjR hiff) hq
  exact .conjI hjud (.conjI hq (SyntaxTopFormulaTyping.abstract_target_type w a b A B n q hjud))

end PPAC.Migration.Internal.NativeTopQuotationValue
