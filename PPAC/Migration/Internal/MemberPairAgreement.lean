import PPAC.Migration.Internal.MemberPairAgreementSyntax

/-! 实际mode0／3环境在所有内部源／目标参数码上消去两参数agreement前提。 -/
namespace PPAC.Migration.Internal.MemberPairAgreement
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem replace_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R x y : Fin m)
    ⟪termReplacementFrame⟫
    (hT : Derives Γ (ArgumentForestProgramSyntax.typedInputs 2 w a b (SyntaxAtomSyntax.two x y))) :
    Derives Γ (MemberPairAgreementSyntax.agreement w mode depth L R L a c x y) := by
  assume_object [2] A in_context Δ with_fact hA
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : IndexTermImageCodeSyntax.converted_rename, h5 => h52 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hT2 : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc)) := of_eq (by simp only [Formula.raise, ArgumentForestProgramSyntax.typedInputs_rename, SyntaxAtomSyntax.two_map]) (lift hT)
  exact raised_coords% (OriginalArgumentPairProgram.replace_iff hZ2) 2 (w mode depth a b c L I R) (Fin.last m).castSucc (Fin.last (m+1)) x.castSucc.castSucc y.castSucc.castSucc h02 h12 h22 h32 h42 h52 hA hT2

source_theorem weaken_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S x y : Fin m)
    ⟪termWeakeningFrame⟫
    (hT : Derives Γ (ArgumentForestProgramSyntax.typedInputs 2 w a b (SyntaxAtomSyntax.two x y))) :
    Derives Γ (MemberPairAgreementSyntax.agreement w mode depth parameter R S a B x y) := by
  assume_object [2] A in_context Δ with_fact hA
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h52 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h62 : IndexTermImageCodeSyntax.converted_rename]
  have hT2 : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc)) := of_eq (by simp only [Formula.raise, ArgumentForestProgramSyntax.typedInputs_rename, SyntaxAtomSyntax.two_map]) (lift hT)
  exact raised_coords% (OriginalArgumentPairProgram.weaken_iff hZ2) 2 (w mode depth parameter a b B I J R S) (Fin.last m).castSucc (Fin.last (m+1)) x.castSucc.castSucc y.castSucc.castSucc h02 h12 h22 h32 h42 h52 h62 hA hT2

end PPAC.Migration.Internal.MemberPairAgreement
