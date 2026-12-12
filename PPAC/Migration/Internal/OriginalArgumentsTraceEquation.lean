import PPAC.Migration.Internal.OriginalArgumentsConsApplication
import PPAC.Migration.Internal.SmallModeArgumentsTrace

/-! 原kind2完整轨迹的精确nil/cons方程；实际arity赋值已消去，保留所有内部候选。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsTraceEquation
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)
model_theorem at_row_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output r V : Fin m) ⟪originalModeNumeral⟫
    (hc : Derives Γ (OriginalTransformRowSyntax.row 2 w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (outcomes w mode depth parameter input output)) :=
  SmallModeArgumentsTrace.at_row_value hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output r V hw hm hc hv

model_theorem at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output r : Fin m) ⟪originalModeNumeral⟫
    (hc : Derives Γ (OriginalTransformRowSyntax.row 2 w mode depth parameter input output r)) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (outcomes w mode depth parameter input output)) :=
  SmallModeArgumentsTrace.at_row hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output r hw hm hc

end PPAC.Migration.Internal.OriginalArgumentsTraceEquation
