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
  obtain_object hP : P := (Formula.mem (Fin.last m) w.castSucc).conj (TermImageQuotationSyntax.images bs w.castSucc (Fin.last m))
    from he1 in Δ : Γ
  have hZ1 := ZFContext.under hZ P
  move_facts (under · P) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
    hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
    hd => hd1 : SyntaxNumeralSyntax.numeral_rename]
  have he2 := TermImageQuotationFields.exists_images hZ1 fs w.castSucc hw1
  obtain_object hQ : Q from he2 in Ξ : Δ
  have hZ2 := ZFContext.under hZ1 Q
  move_facts (under · Q) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
    hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
    hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename]
  have hP2 : Derives Ξ ((Formula.mem (Fin.last m).castSucc w.castSucc.castSucc).conj (TermImageQuotationSyntax.images bs w.castSucc.castSucc (Fin.last m).castSucc)) := of_eq (by simp only [P, Formula.raise, Formula.rename, TermImageQuotationSyntax.images_rename]) (under hP Q)
  have hR := raised_coords% (TermImageQuotationTyping.term_list hZ2 bs) 2 (w a c d) (Fin.last m).castSucc hw2 ha2 hc2 hd2 (.conjR hP2)
  have hS := raised_coords% (TermImageQuotationTyping.term_list hZ2 fs) 2 (w b c d) (Fin.last (m+1)) hw2 hb2 hc2 hd2 (.conjR hQ)
  have hE : Derives Ξ (raised_coords% (environment bs fs) 2 (w a b c d) (Fin.last m).castSucc (Fin.last (m+1))) := .conjI (.conjI (.conjR hP2) (.conjR hQ)) (.conjI hR hS)
  have ho := raised_coords% (intro_exists bs fs) 2 (w a b c d) (Fin.last m).castSucc (Fin.last (m+1)) hE
  exact of_eq (by simp only [Formula.raise, existsEnvironment_rename]) ho

end PPAC.Migration.Internal.TermQuotationEnvironment
