import PPAC.Migration.Internal.FreeWeakenResultRows
import PPAC.Migration.Internal.OriginalBoundIdentity
import PPAC.Migration.Internal.OriginalFreeReplace

/-! 四个原mode0/3变量分支的统一对象规格；外部Bool仅索引固定有限原规则模式。 -/
namespace PPAC.Migration.Internal.OriginalScalarValues
open Source SourceAlgebra SourceLogic OmegaSyntax

def valueSpec {m} (three bound : Bool) (w parameter input idx output : Fin m) : Formula m :=
  if bound then .equal output input else
    if three then LookupTableExecutionSyntax.executed w parameter idx output else FreeWeakenValueSyntax.shifted w idx output

derive_rename valueSpec {m k} (three bound : Bool) (w parameter input idx output : Fin m) (ρ : Fin m → Fin k) by
  cases bound with
  | true => rfl
  | false =>
    cases three with
    | true => exact LookupTableExecutionSyntax.executed_rename w parameter idx output ρ
    | false => exact FreeWeakenValueSyntax.shifted_rename w idx output ρ

theorem trace_iff_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three bound : Bool)
    (w r idx : Fin m) (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) (xs 0)))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3))) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (valueSpec three bound w (xs 2) (xs 3) idx (xs 4))) := by
  cases bound with
  | true => exact OriginalBoundIdentity.trace_iff_identity hZ three w r idx xs hw hc hm hv
  | false =>
    cases three with
    | true => exact OriginalFreeReplace.trace_iff_execution hZ w r idx xs hw hc hm hv
    | false => exact OriginalFreeWeaken.trace_iff_shifted hZ w r idx xs hw hc hm hv

end PPAC.Migration.Internal.OriginalScalarValues
