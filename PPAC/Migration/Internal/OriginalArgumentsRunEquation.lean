import PPAC.Migration.Internal.OriginalArgumentRoots
import PPAC.Migration.Internal.SmallModeArgumentsRun

/-! 原mode0/3参数列表整体运行的精确双向方程，arity赋值与根行码均由对象量词消去。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsRunEquation
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)

model_hypotheses originalArgumentFieldFrame :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) mode))
  (hd : Derives Γ (.mem depth w))

model_theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w)) :
    Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth parameter input output).iff (outcomes w mode depth parameter input output)) :=
  SmallModeArgumentsRun.run_iff hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output hw hm hd hp

end PPAC.Migration.Internal.OriginalArgumentsRunEquation
