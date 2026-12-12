import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.OriginalFormulaCorrectnessInduction

/-! 原mode0完整公式运行与自由头槽弱化的全内部对应；实际四码表在对象EX中取得并消去。 -/
namespace PPAC.Migration.Internal.OriginalWeakenFormulaRun
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxTypeLocalTransfer (iff_trans)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_codes_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth P a b B n q I J R S : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
    (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth P))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (hJ : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hE : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b a B)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth P n q).iff
      (SyntaxWeakenFreeSyntax.weakened w a b B n q)) := by
  have hf := OriginalOperationFrameRules.from_weaken hZ w mode depth P a b B I J R S hw hm hd hI hJ (.conjL hE) (.conjR hE)
  have hr := OriginalFormulaCorrectnessInduction.run_iff_execution hZ false w n mode depth P a b B I J R S q hw hf hn
  have hi := IndexFormulaRenameBridge.program_iff hZ w I J R S a b a B n q hw hE
  have hs := SyntaxWeakenFreeUnique.at_codes_iff hZ w a b B n q I J hw hI hJ
  exact iff_trans hr (iff_trans hi (.conjI (.conjR hs) (.conjL hs)))

theorem typed_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth P a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
    (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth P))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hB : Derives Γ (successor B b)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth P n q).iff
      (SyntaxWeakenFreeSyntax.weakened w a b B n q)) := by
  have ha := Derives.conjL (.conjR (FormulaCodeProperties.guards w n a b hn))
  have hb := Derives.conjR (.conjR (FormulaCodeProperties.guards w n a b hn))
  obtain_zf hZ ⟨I, hI⟩ from (SyntaxIdentityCode.exists_code hZ w a hw ha)
    lifting [w mode depth P a b B n q] keeping [hw, hm, hd, hn, hB, hb]
  obtain_zf hZ ⟨J, hJ⟩ from (SyntaxFreeShiftCode.exists_code hZ w b B hw hb hB)
    lifting [w mode depth P a b B n q I] keeping [hw, hm, hd, hn, hI]
  obtain_zf hZ ⟨R S, hE⟩ from (IndexTermImageEnvironment.exists_environment hZ w I J a b a B hw
    (SyntaxIdentityCode.map_code w a I hI) (SyntaxFreeShiftCode.map_code w b B J hJ))
    lifting [w mode depth P a b B n q I J] keeping [hw, hm, hd, hn, hI, hJ]
  close_raised [Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename,
    SyntaxWeakenFreeSyntax.weakened_rename] from
    at_codes_iff hZ w mode depth P a b B n q I J R S hw hm hd hn hI hJ hE

theorem program_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth P a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
    (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth P))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hB : Derives Γ (successor B b)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth P n q).iff
      (WeakenFreeProgramSyntax.executed w a b B n q)) :=
  iff_trans (typed_iff hZ w mode depth P a b B n q hw hm hd hn hB)
    (let he := WeakenFreeProgramCorrectness.executed_iff hZ w a b B n q hw; .conjI (.conjR he) (.conjL he))

end PPAC.Migration.Internal.OriginalWeakenFormulaRun
