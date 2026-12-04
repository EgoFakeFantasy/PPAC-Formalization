import PPAC.Migration.Internal.AtomicTermAgreementSyntax

/-! 实际mode0／3项环境推导整个内部受检项程序agreement，不添加比较公理。 -/
namespace PPAC.Migration.Internal.AtomicTermAgreement
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem replace_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R : Fin m)
    ⟪termReplacementFrame⟫ :
    Derives Γ (AtomicTermAgreementSyntax.agreement w mode depth L R L a b a c) := by
  assume_object [2] A in_context Δ with_fact hA
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : IndexTermImageCodeSyntax.converted_rename, h5 => h52 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hOriginal := raised_coords% (OriginalNumericTermProgram.replace_on_term hZ2) 2 (w mode depth a b c L I R) (Fin.last m).castSucc (Fin.last (m+1)) h02 h12 h22 h32 h42 h52 hA
  have hR := IndexTermImageCodeTyping.term_list true _ _ _ _ _ _ h42
  have hMaps : Derives Δ (raised_coords% SyntaxMixedImageCodeSyntax.termLists 2 (w a b a c R L)) := .conjI hR h52
  have hChecked := raised_coords% AtomicTermAgreementSyntax.checked_iff_run 2 (w R L a b a c) (Fin.last m).castSucc (Fin.last (m+1)) hMaps hA
  exact SyntaxTypeLocalTransfer.iff_trans hOriginal (.conjI (.conjR hChecked) (.conjL hChecked))

source_theorem weaken_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S : Fin m)
    ⟪termWeakeningFrame⟫ :
    Derives Γ (AtomicTermAgreementSyntax.agreement w mode depth parameter R S a b a B) := by
  assume_object [2] A in_context Δ with_fact hA
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h52 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h62 : IndexTermImageCodeSyntax.converted_rename]
  have hOriginal := raised_coords% (OriginalNumericTermProgram.weaken_on_term hZ2) 2 (w mode depth parameter a b B I J R S) (Fin.last m).castSucc (Fin.last (m+1)) h02 h12 h22 h32 h42 h52 h62 hA
  have hR := IndexTermImageCodeTyping.term_list true _ _ _ _ _ _ h52
  have hS := IndexTermImageCodeTyping.term_list false _ _ _ _ _ _ h62
  have hMaps : Derives Δ (raised_coords% SyntaxMixedImageCodeSyntax.termLists 2 (w a b a B R S)) := .conjI hR hS
  have hChecked := raised_coords% AtomicTermAgreementSyntax.checked_iff_run 2 (w R S a b a B) (Fin.last m).castSucc (Fin.last (m+1)) hMaps hA
  exact SyntaxTypeLocalTransfer.iff_trans hOriginal (.conjI (.conjR hChecked) (.conjL hChecked))

end PPAC.Migration.Internal.AtomicTermAgreement
