import PPAC.Migration.Internal.AtomicTermAgreementSyntax

/-! 实际mode0／3项环境推导整个内部受检项程序agreement，不添加比较公理。 -/
namespace PPAC.Migration.Internal.AtomicTermAgreement
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem replace_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R : Fin m)
    (h0 : Derives Γ (omega w))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
    (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth L))
    (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (h4 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a c))
    (h5 : Derives Γ (SyntaxMixedImageCodeSyntax.termList w b a c L)) :
    Derives Γ (AtomicTermAgreementSyntax.agreement w mode depth L R L a b a c) := by
  assume_object [2] A : SyntaxTermSyntax.term w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : IndexTermImageCodeSyntax.converted_rename, h5 => h52 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have hOriginal := OriginalNumericTermProgram.replace_on_term hZ2 w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc L.castSucc.castSucc I.castSucc.castSucc R.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) h02 h12 h22 h32 h42 h52 hA
  have hR := IndexTermImageCodeTyping.term_list true _ _ _ _ _ _ h42
  have hMaps : Derives Δ (SyntaxMixedImageCodeSyntax.termLists w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc R.castSucc.castSucc L.castSucc.castSucc) := .conjI hR h52
  have hChecked := AtomicTermAgreementSyntax.checked_iff_run w.castSucc.castSucc R.castSucc.castSucc L.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hMaps hA
  exact SyntaxTypeLocalTransfer.iff_trans hOriginal (.conjI (.conjR hChecked) (.conjL hChecked))

theorem weaken_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S : Fin m)
    (h0 : Derives Γ (omega w))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
    (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth parameter))
    (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (h4 : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (h5 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a B))
    (h6 : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a B)) :
    Derives Γ (AtomicTermAgreementSyntax.agreement w mode depth parameter R S a b a B) := by
  assume_object [2] A : SyntaxTermSyntax.term w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h52 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h62 : IndexTermImageCodeSyntax.converted_rename]
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have hOriginal := OriginalNumericTermProgram.weaken_on_term hZ2 w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc parameter.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc I.castSucc.castSucc J.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) h02 h12 h22 h32 h42 h52 h62 hA
  have hR := IndexTermImageCodeTyping.term_list true _ _ _ _ _ _ h52
  have hS := IndexTermImageCodeTyping.term_list false _ _ _ _ _ _ h62
  have hMaps : Derives Δ (SyntaxMixedImageCodeSyntax.termLists w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc a.castSucc.castSucc B.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc) := .conjI hR hS
  have hChecked := AtomicTermAgreementSyntax.checked_iff_run w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc a.castSucc.castSucc B.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hMaps hA
  exact SyntaxTypeLocalTransfer.iff_trans hOriginal (.conjI (.conjR hChecked) (.conjL hChecked))

end PPAC.Migration.Internal.AtomicTermAgreement
