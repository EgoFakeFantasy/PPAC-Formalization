import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.OriginalFormulaCorrectnessInduction
import PPAC.Migration.Internal.EmptyBoundFreeInputs

/-! 原mode3整条公式运行与实际自由替换特化的全内部双条件；码表在对象存在量词内取得。 -/
namespace PPAC.Migration.Internal.OriginalFreeSubstFormulaRun
open Source SourceAlgebra SourceLogic OmegaSyntax FormulaCodeCongruence SyntaxTypeLocalTransfer
attribute [local irreducible] NaturalRecursionSyntax.matrix

model_hypotheses freeSubstitutionExecution :=
  (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
  (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth L))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n b a))

model_theorem at_codes_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth b a c L n q I J R : Fin m)
    ⟪freeSubstitutionExecution⟫
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w b I))
    (hJ : Derives Γ (SyntaxFreeSubstSyntax.codeConversion w a c L J))
    (hR : Derives Γ (IndexTermImageCodeSyntax.converted true w I R b b c)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff
      (SyntaxFormulaFreeSubstSyntax.substituted w b a c L n q)) := by
  have hf := OriginalOperationFrameRules.from_replace w mode depth L b a c I J R L hm hd hI hJ hR
  have hr := OriginalFormulaCorrectnessInduction.run_iff_execution hZ true w n mode depth L b a c I J R L q hw hf hn
  have hb := Derives.conjL (.conjR (FormulaCodeProperties.guards w n b a hn))
  have he := FreeSubstImageCode.same_code hZ w a b c L J hw hb hJ
  have hi := IndexFormulaRenameBridge.program_iff hZ w I J R L b a b c n q hw (.conjI hR he)
  have hs := SyntaxFormulaFreeSubstUnique.at_codes_iff hZ w b a c L n q I J hw hI hJ
  exact iff_trans hr (iff_trans hi (.conjI (.conjR hs) (.conjL hs)))

model_theorem from_list_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth b a c L n q : Fin m)
    ⟪freeSubstitutionExecution⟫
    (hL : Derives Γ (SyntaxFreeSubstSyntax.termList w a c L))
    : Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff (SyntaxFormulaFreeSubstSyntax.substituted w b a c L n q)) := by
  have hb := Derives.conjL (.conjR (FormulaCodeProperties.guards w n b a hn))
  obtain_zf hZ ⟨I, hI⟩ from (SyntaxIdentityCode.exists_code hZ w b hw hb)
    lifting [w mode depth b a c L n q] keeping [hw, hm, hd, hn, hL]
  obtain_zf hZ ⟨J, hJ⟩ from (SyntaxFreeSubstCode.from_list hZ w a c L hw hL)
    lifting [w mode depth b a c L n q I] keeping [hw, hm, hd, hn, hI]
  have hc := Derives.conjR (SyntaxMapCodeDecode.contexts w a c J
    (SyntaxFreeSubstCode.map_of_conversion w a c L J hJ))
  obtain_zf hZ ⟨R, hR⟩ from (FreeSubstImageCode.identity_image_exists hZ w b c I hw hc hI)
    lifting [w mode depth b a c L n q I J] keeping [hw, hm, hd, hn, hI, hJ]
  close_raised [Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename,
    SyntaxFormulaFreeSubstSyntax.substituted_rename] from
    at_codes_iff hZ w mode depth b a c L n q I J R hw hm hd hn hI hJ hR

model_theorem program_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth b a c L n q : Fin m)
    ⟪freeSubstitutionExecution⟫
    (hL : Derives Γ (SyntaxFreeSubstSyntax.termList w a c L))
    : Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff (FreeSubstProgramSyntax.executed w b a c L n q)) := by
  have hr := from_list_iff hZ w mode depth b a c L n q hw hm hd hn hL
  have hp := FreeSubstProgramCorrectness.executed_iff hZ w b a c L n q hw
  exact iff_trans hr (.conjI (.conjR hp) (.conjL hp))

model_theorem empty_bound_arguments_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth b a z c L n q : Fin m) ⟪freeSubstitutionExecution⟫
    (hz : Derives Γ (empty z)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z c L)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff
      (FreeSubstProgramSyntax.executed w b a c L n q)) :=
  program_iff hZ w mode depth b a c L n q hw hm hd hn (EmptyBoundFreeInputs.list_free hZ w a z c L hw hz hL)

end PPAC.Migration.Internal.OriginalFreeSubstFormulaRun
