import PPAC.Migration.Internal.SmallModeFormulaRun
import PPAC.Migration.Internal.OriginalFormulaOutcomesNaturality

/-! 原mode0/3全部十一公式整体运行的精确双向方程，arity赋值与根行码均由对象量词消去。 -/
namespace PPAC.Migration.Internal.OriginalFormulaRunEquation
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalFormulaTraceEquation
open SyntaxRenameQuerySyntax (of_eq)

model_theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter input output).iff (outcomes w mode depth parameter input output)) :=
  SmallModeFormulaRun.run_iff hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output hw hm hd hp

end PPAC.Migration.Internal.OriginalFormulaRunEquation
