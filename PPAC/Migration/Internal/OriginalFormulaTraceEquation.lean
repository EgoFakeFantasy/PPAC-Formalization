import PPAC.Migration.Internal.SmallModeFormulaTrace

/-! Formula trace equations for the original modes 0 and 3. -/
namespace PPAC.Migration.Internal.OriginalFormulaTraceEquation
open Source SourceLogic OmegaSyntax

theorem at_row_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output r V : Fin m) (hw : Derives Γ (omega w))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) mode))
    (hc : Derives Γ (OriginalTransformRowSyntax.row 3 w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (outcomes w mode depth parameter input output)) :=
  SmallModeFormulaTrace.at_row_value hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output r V hw hm hc hv

theorem at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output r : Fin m) (hw : Derives Γ (omega w))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) mode))
    (hc : Derives Γ (OriginalTransformRowSyntax.row 3 w mode depth parameter input output r)) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (outcomes w mode depth parameter input output)) :=
  SmallModeFormulaTrace.at_row hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output r hw hm hc

end PPAC.Migration.Internal.OriginalFormulaTraceEquation
