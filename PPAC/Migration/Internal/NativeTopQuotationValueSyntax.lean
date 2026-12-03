import PPAC.Migration.Internal.NativeTopQuotationCorrespondence

/-! 首槽操作、准确原生quotation及原目标FormulaCode在同一对象输出码上的联合唯一纤维。 -/
namespace PPAC.Migration.Internal.NativeTopQuotationValueSyntax
open Source SourceAlgebra SourceLogic

def instantiateValue {m} {bound free : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm (YesMetaZFC.SetTheory.SetSort.set :: bound) free) (replacement : PureSyntaxQuotation.Tm bound free)
    (w a b A t n q : Fin m) : Formula m := (SyntaxTopFormulaSyntax.instantiated w a b A t n q).conj
  ((PureQuotationSyntax.formula (input.instantiateTop replacement) w q).conj (FormulaCodeSyntax.formulaCode w q a b))

def abstractValue {m} {bound free : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm bound (YesMetaZFC.SetTheory.SetSort.set :: free))
    (w a b A B n q : Fin m) : Formula m := (SyntaxTopFormulaSyntax.abstracted w a b A B n q).conj
  ((PureQuotationSyntax.formula (input.abstractFreeTop) w q).conj (FormulaCodeSyntax.formulaCode w q A b))

end PPAC.Migration.Internal.NativeTopQuotationValueSyntax
