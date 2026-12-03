import PPAC.Migration.Internal.MemberPairAgreementSyntax

/-! 实际mode0／3环境在所有内部源／目标参数码上消去两参数agreement前提。 -/
namespace PPAC.Migration.Internal.MemberPairAgreement
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem replace_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R x y : Fin m)
    (h0 : Derives Γ (omega w))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
    (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth L))
    (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (h4 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a c))
    (h5 : Derives Γ (SyntaxMixedImageCodeSyntax.termList w b a c L))
    (hT : Derives Γ (ArgumentForestProgramSyntax.typedInputs 2 w a b (SyntaxAtomSyntax.two x y))) :
    Derives Γ (MemberPairAgreementSyntax.agreement w mode depth L R L a c x y) := by
  assume_object [2] A : SyntaxForestSyntax.forest 2 w.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc) (Fin.last m).castSucc
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : IndexTermImageCodeSyntax.converted_rename, h5 => h52 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hT2 : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc)) := of_eq (by simp only [Formula.raise, ArgumentForestProgramSyntax.typedInputs_rename, SyntaxAtomSyntax.two_map]) (lift hT)
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  exact OriginalArgumentPairProgram.replace_iff hZ2 w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc L.castSucc.castSucc I.castSucc.castSucc R.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) x.castSucc.castSucc y.castSucc.castSucc h02 h12 h22 h32 h42 h52 hA hT2

theorem weaken_agreement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S x y : Fin m)
    (h0 : Derives Γ (omega w))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
    (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth parameter))
    (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (h4 : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (h5 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a B))
    (h6 : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a B))
    (hT : Derives Γ (ArgumentForestProgramSyntax.typedInputs 2 w a b (SyntaxAtomSyntax.two x y))) :
    Derives Γ (MemberPairAgreementSyntax.agreement w mode depth parameter R S a B x y) := by
  assume_object [2] A : SyntaxForestSyntax.forest 2 w.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc) (Fin.last m).castSucc
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two h A
  move_facts lift with [h0 => h02, h1 => h12 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h22 : OriginalTermTraceSyntax.metadata_rename, h3 => h32 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h42 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h52 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h62 : IndexTermImageCodeSyntax.converted_rename]
  have hT2 : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (SyntaxAtomSyntax.two x.castSucc.castSucc y.castSucc.castSucc)) := of_eq (by simp only [Formula.raise, ArgumentForestProgramSyntax.typedInputs_rename, SyntaxAtomSyntax.two_map]) (lift hT)
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  exact OriginalArgumentPairProgram.weaken_iff hZ2 w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc parameter.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc I.castSucc.castSucc J.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) x.castSucc.castSucc y.castSucc.castSucc h02 h12 h22 h32 h42 h52 h62 hA hT2

end PPAC.Migration.Internal.MemberPairAgreement
