import PPAC.Migration.Internal.OriginalArgumentCaseSyntax
import PPAC.Migration.Internal.SmallModeArgumentsNilApplication

/-! 原nilArguments的arity=3存在赋值实际消去／构造，保持任意内部候选行。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsNilApplication
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (nilArguments rules)

model_theorem application_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter input output r V : Fin m) ⟪originalModeNumeral⟫
    (hc : Derives Γ (OriginalTransformRowSyntax.row 2 w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornApplicationSyntax.application nilArguments w r V).iff (OriginalArgumentCaseSyntax.nilData w input output)) :=
  SmallModeArgumentsNilApplication.application_iff hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter input output r V hw hm hc hv

end PPAC.Migration.Internal.OriginalArgumentsNilApplication
