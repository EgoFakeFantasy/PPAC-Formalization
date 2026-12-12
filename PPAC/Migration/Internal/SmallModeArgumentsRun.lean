import PPAC.Migration.Internal.SmallModeArgumentsTrace
import PPAC.Migration.Internal.OriginalArgumentRoots

/-! 原每个固定k<4模式参数列表整体运行的精确双向方程，arity赋值与根行码均由对象量词消去。 -/
namespace PPAC.Migration.Internal.SmallModeArgumentsRun
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)

family_theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (hk : k < 4)
    (w mode depth parameter input output : Fin m) ⟪smallArgumentFieldFrame [modeIndex => k]⟫ (hp : Derives Γ (.mem parameter w)) :
    Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth parameter input output).iff (outcomes w mode depth parameter input output)) := by
  apply OriginalTransformRowRun.run_iff hZ 2 k w mode depth parameter input output _ _
    (outcomes_rename w mode depth parameter input output Fin.castSucc) hw hm hd hp
  · exact OriginalArgumentRoots.outcomes_natural (ZFContext.add hZ _) w mode depth parameter input output (add hw _) (.hyp (Or.inl rfl))
  · intro _ _ _ hZ1 hw1 hm1 hr
    exact SmallModeArgumentsTrace.at_row hZ1 k hk _ _ _ _ _ _ _ hw1 hm1 hr

end PPAC.Migration.Internal.SmallModeArgumentsRun
