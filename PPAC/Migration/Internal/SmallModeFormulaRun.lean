import PPAC.Migration.Internal.SmallModeFormulaTrace
import PPAC.Migration.Internal.OriginalFormulaOutcomesNaturality

/-! 每个固定mode<4的原完整Run3与原十一outcomes双条件；所有根行和全根集合见证实际消去。 -/
namespace PPAC.Migration.Internal.SmallModeFormulaRun
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalFormulaTraceEquation
open SyntaxRenameQuerySyntax (of_eq)

model_theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter input output : Fin m) ⟪smallArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter input output).iff (outcomes w mode depth parameter input output)) := by
  apply OriginalTransformRowRun.run_iff hZ 3 modeIndex w mode depth parameter input output _ _
    (outcomes_rename w mode depth parameter input output Fin.castSucc) hw hm hd hp
  · exact OriginalFormulaOutcomesNaturality.outcomes_natural (ZFContext.add hZ _) w mode depth parameter input output (add hw _) (.hyp (Or.inl rfl))
  · intro _ _ _ hZ1 hw1 hm1 hr
    exact SmallModeFormulaTrace.at_row hZ1 modeIndex hSmall _ _ _ _ _ _ _ hw1 hm1 hr

end PPAC.Migration.Internal.SmallModeFormulaRun
