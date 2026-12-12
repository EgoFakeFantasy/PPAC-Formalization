import PPAC.Migration.Internal.SmallModeArgumentsGuard

/-! 原nilArguments的mode<4守卫在内部Num0/Num3上实际消去，保留自然赋值。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsModeGuard
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (nilArguments)

theorem nil_guard {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (w : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) (env 0))) :
    Derives Γ (HornRuleSyntax.guards nilArguments.guards w env) :=
  SmallModeArgumentsGuard.nil_guard hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w env hw hn hm

end PPAC.Migration.Internal.OriginalArgumentsModeGuard
