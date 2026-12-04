import PPAC.Migration.Internal.OriginalNumericTermValueTransfer

/-! 原模式0／3实际有类型唯一输出；比较前提由实际环境正式消去。 -/
namespace PPAC.Migration.Internal.OriginalNumericTermFiber
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalNumericTermValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem replace_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth a b c L I R n : Fin m)
    ⟪termReplacementFrame⟫
    (h6 : Derives Γ (SyntaxTermSyntax.term w a b n))
    : Derives Γ (agreement w mode depth L R L n) := by
  apply Derives.allI
  let Δ := Context.image Formula.raise Γ
  carry_facts Δ via (Derives.rename Fin.castSucc) with [h0 ⇒ g0 normalize [omega_rename] ,
    h1 ⇒ g1 normalize [SyntaxNumeralSyntax.numeral_rename] ,
    h2 ⇒ g2 normalize [OriginalTermTraceSyntax.metadata_rename] ,
    h3 ⇒ g3 normalize [SyntaxIdentityMapSyntax.identityCode_rename] ,
    h4 ⇒ g4 normalize [IndexTermImageCodeSyntax.converted_rename] ,
    h5 ⇒ g5 normalize [SyntaxMixedImageCodeSyntax.termList_rename] , h6 ⇒ g6 normalize [SyntaxTermSyntax.term_rename]]
  exact OriginalNumericTermProgram.replace_on_term (ZFContext.rename hZ Fin.castSucc) w.castSucc mode.castSucc depth.castSucc a.castSucc b.castSucc c.castSucc L.castSucc I.castSucc R.castSucc n.castSucc (Fin.last m) g0 g1 g2 g3 g4 g5 g6

source_theorem replace_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth a b c L I R n : Fin m)
    ⟪termReplacementFrame⟫
    (h6 : Derives Γ (SyntaxTermSyntax.term w a b n))
    : Derives Γ (fiber w mode depth L a c n) := by
  have henv : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a b a c R L) := .conjI (IndexTermImageCodeTyping.term_list true w I R a a c h4) h5
  have hf := TermTransformProgramValue.actual_fiber hZ w R L a b a c n h0 (.conjI henv h6)
  exact OriginalNumericTermValueTransfer.fiber_of_program w mode depth L R L a b a c n
    (replace_agreement hZ w mode depth a b c L I R n h0 h1 h2 h3 h4 h5 h6) hf

source_theorem weaken_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth parameter a b B I J R S n : Fin m)
    ⟪termWeakeningFrame⟫
    (h7 : Derives Γ (SyntaxTermSyntax.term w a b n))
    : Derives Γ (agreement w mode depth parameter R S n) := by
  apply Derives.allI
  let Δ := Context.image Formula.raise Γ
  carry_facts Δ via (Derives.rename Fin.castSucc) with [h0 ⇒ g0 normalize [omega_rename] ,
    h1 ⇒ g1 normalize [SyntaxNumeralSyntax.numeral_rename] ,
    h2 ⇒ g2 normalize [OriginalTermTraceSyntax.metadata_rename] ,
    h3 ⇒ g3 normalize [SyntaxIdentityMapSyntax.identityCode_rename] ,
    h4 ⇒ g4 normalize [SyntaxFreeShiftSyntax.shiftCode_rename] ,
    h5 ⇒ g5 normalize [IndexTermImageCodeSyntax.converted_rename] ,
    h6 ⇒ g6 normalize [IndexTermImageCodeSyntax.converted_rename] , h7 ⇒ g7 normalize [SyntaxTermSyntax.term_rename]]
  exact OriginalNumericTermProgram.weaken_on_term (ZFContext.rename hZ Fin.castSucc) w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc B.castSucc I.castSucc J.castSucc R.castSucc S.castSucc n.castSucc (Fin.last m) g0 g1 g2 g3 g4 g5 g6 g7

source_theorem weaken_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth parameter a b B I J R S n : Fin m)
    ⟪termWeakeningFrame⟫
    (h7 : Derives Γ (SyntaxTermSyntax.term w a b n))
    : Derives Γ (fiber w mode depth parameter a B n) := by
  have henv : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a b a B R S) := .conjI (IndexTermImageCodeTyping.term_list true w I R a a B h5) (IndexTermImageCodeTyping.term_list false w J S b a B h6)
  have hf := TermTransformProgramValue.actual_fiber hZ w R S a b a B n h0 (.conjI henv h7)
  exact OriginalNumericTermValueTransfer.fiber_of_program w mode depth parameter R S a b a B n
    (weaken_agreement hZ w mode depth parameter a b B I J R S n h0 h1 h2 h3 h4 h5 h6 h7) hf

source_theorem replace_promise {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth a b c L I R : Fin m)
    ⟪termReplacementFrame⟫
    : Derives Γ (promise w mode depth L a b a c) := by
  assume_object [1] E in_context Δ
  move_facts (under · E) with [h0 => g0, h1 => g1 : SyntaxNumeralSyntax.numeral_rename,
    h2 => g2 : OriginalTermTraceSyntax.metadata_rename, h3 => g3 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => g4 : IndexTermImageCodeSyntax.converted_rename, h5 => g5 : SyntaxMixedImageCodeSyntax.termList_rename]
  exact replace_fiber (ZFContext.under hZ E) w.castSucc mode.castSucc depth.castSucc a.castSucc b.castSucc c.castSucc L.castSucc I.castSucc R.castSucc (Fin.last m) g0 g1 g2 g3 g4 g5 (.hyp (Or.inl rfl))

source_theorem weaken_promise {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth parameter a b B I J R S : Fin m)
    ⟪termWeakeningFrame⟫
    : Derives Γ (promise w mode depth parameter a b a B) := by
  assume_object [1] E in_context Δ
  move_facts (under · E) with [h0 => g0, h1 => g1 : SyntaxNumeralSyntax.numeral_rename,
    h2 => g2 : OriginalTermTraceSyntax.metadata_rename, h3 => g3 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => g4 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => g5 : IndexTermImageCodeSyntax.converted_rename,
    h6 => g6 : IndexTermImageCodeSyntax.converted_rename]
  exact weaken_fiber (ZFContext.under hZ E) w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc B.castSucc I.castSucc J.castSucc R.castSucc S.castSucc (Fin.last m) g0 g1 g2 g3 g4 g5 g6 (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.OriginalNumericTermFiber
