import PPAC.Migration.Internal.OriginalLogicalFromInduction

/-! 实际自由变量项像转换的列表必满足自由变量替换码合同，不额外限制原转换结果。 -/
namespace PPAC.Migration.Internal.OriginalFreeImageConversion
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem list_subst {m} {Γ : Context m} (w b c L S J : Fin m)
    (he : Derives Γ (.equal L S)) (hc : Derives Γ (SyntaxFreeSubstSyntax.codeConversion w b c L J)) :
    Derives Γ (SyntaxFreeSubstSyntax.codeConversion w b c S J) := by
  subst_object he in hc at_matrix
    (SyntaxFreeSubstSyntax.codeConversion w.castSucc b.castSucc c.castSucc (Fin.last m) J.castSucc) via [SyntaxFreeSubstSyntax.codeConversion_rename]

theorem from_converted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w J S b a c : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a c)) :
    Derives Γ (SyntaxFreeSubstSyntax.codeConversion w b c S J) := by
  have hi := IndexTermImageCodeTyping.input_of_converted false w J S b a c hc
  obtain_object hB : B from (SyntaxFreeSubstCode.from_map hZ w b c J hw (.conjR hi)) in Δ : Γ
  move_facts (under · B) with [hw => hw1, hc => hc1 : IndexTermImageCodeSyntax.converted_rename]
  have ha1 : Derives Δ (.mem a.castSucc w.castSucc) := under (.conjL (.conjL hi)) B
  have he := FreeSubstImageCode.converted_unique_same_code (ZFContext.under hZ B) w.castSucc b.castSucc a.castSucc c.castSucc (Fin.last m) J.castSucc S.castSucc hw1 ha1 hB hc1
  have ho := list_subst w.castSucc b.castSucc c.castSucc (Fin.last m) S.castSucc J.castSucc (eq_symm he) hB
  exact of_eq (SyntaxFreeSubstSyntax.codeConversion_rename w b c S J Fin.castSucc).symm ho

end PPAC.Migration.Internal.OriginalFreeImageConversion
