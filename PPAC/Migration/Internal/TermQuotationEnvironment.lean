import PPAC.Migration.Internal.TermQuotationEnvironmentSyntax

/-! 两张原项像quotation码在对象量词内实际存在，构成合法混合环境并具有实际唯一码对。 -/
namespace PPAC.Migration.Internal.TermQuotationEnvironment
open Source SourceAlgebra SourceLogic OmegaSyntax TermQuotationEnvironmentSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_environment {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {bound free : PureSyntaxQuotation.Ctx}
    (bs fs : List (PureSyntaxQuotation.Tm bound free)) (w a b c d : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral bs.length a)) (hb : Derives Γ (SyntaxNumeralSyntax.numeral fs.length b))
    (hc : Derives Γ (SyntaxNumeralSyntax.numeral bound.length c)) (hd : Derives Γ (SyntaxNumeralSyntax.numeral free.length d)) :
    Derives Γ (existsEnvironment bs fs w a b c d) := by
  have he1 := TermImageQuotationFields.exists_images hZ bs w hw
  obtain_object P := (Formula.mem (Fin.last m) w.castSucc).conj (TermImageQuotationSyntax.images bs w.castSucc (Fin.last m))
    from he1 in Δ : Γ
  have hZ1 := ZFContext.under hZ P
  move_facts (under · P) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
    hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
    hd => hd1 : SyntaxNumeralSyntax.numeral_rename]
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have he2 := TermImageQuotationFields.exists_images hZ1 fs w.castSucc hw1
  obtain_object Q := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (TermImageQuotationSyntax.images fs w.castSucc.castSucc (Fin.last (m+1)))
    from he2 in Ξ : Δ
  have hZ2 := ZFContext.under hZ1 Q
  move_facts (under · Q) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
    hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
    hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename]
  have hP2 : Derives Ξ ((Formula.mem (Fin.last m).castSucc w.castSucc.castSucc).conj (TermImageQuotationSyntax.images bs w.castSucc.castSucc (Fin.last m).castSucc)) := of_eq (by simp only [P, Formula.raise, Formula.rename, TermImageQuotationSyntax.images_rename]) (under hP Q)
  have hQ : Derives Ξ Q := .hyp (Or.inl rfl)
  have hR := TermImageQuotationTyping.term_list hZ2 bs w.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc hw2 ha2 hc2 hd2 (.conjR hP2)
  have hS := TermImageQuotationTyping.term_list hZ2 fs w.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last (m+1)) hw2 hb2 hc2 hd2 (.conjR hQ)
  have hE : Derives Ξ (environment bs fs w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))) := .conjI (.conjI (.conjR hP2) (.conjR hQ)) (.conjI hR hS)
  have ho := intro_exists bs fs w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hE
  exact of_eq (by simp only [Formula.raise, existsEnvironment_rename]) ho

end PPAC.Migration.Internal.TermQuotationEnvironment
