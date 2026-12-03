import PPAC.Migration.Internal.PureQuotationFormulaTyping

/-! 所有纯公式quotation模式在其精确内部上下文中实际取得带FormulaCode类型的唯一值。 -/
namespace PPAC.Migration.Internal.PureQuotationTypedFormulas
open Source SourceAlgebra SourceLogic OmegaSyntax PureQuotationTypedSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_typed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {bound free : PureSyntaxQuotation.Ctx}
    (input : PureSyntaxQuotation.Fm bound free) (w b f : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (SyntaxNumeralSyntax.numeral bound.length b)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral free.length f)) :
    Derives Γ (formulaExists input w b f) := by
  have he := OriginalTreeQuotationExistence.tree_exists hZ (PureSyntaxQuotation.formulaTree input) w hw
  obtain_object P := (Formula.mem (Fin.last m) w.castSucc).conj (PureQuotationSyntax.formula input w.castSucc (Fin.last m))
    from he in Δ : Γ
  have hZ1 := ZFContext.under hZ P
  move_facts (under · P) with [hw => hw1, hb => hb1 : SyntaxNumeralSyntax.numeral_rename,
    hf => hf1 : SyntaxNumeralSyntax.numeral_rename]
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have ht := PureQuotationFormulaTyping.formula_type hZ1 input w.castSucc b.castSucc f.castSucc (Fin.last m) hw1 hb1 hf1 (.conjR hP)
  have ho := intro_formula_exists input w.castSucc b.castSucc f.castSucc (Fin.last m) (.conjI (.conjR hP) ht)
  exact of_eq (formulaExists_rename input w b f Fin.castSucc).symm ho

end PPAC.Migration.Internal.PureQuotationTypedFormulas
