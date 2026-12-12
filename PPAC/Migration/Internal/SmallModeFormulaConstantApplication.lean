import PPAC.Migration.Internal.OriginalFormulaArityApplications

/-! 每个固定mode<4的原常量arity赋值正式消去／重建；原三槽赋值、界和真实trace不变。 -/
namespace PPAC.Migration.Internal.SmallModeFormulaConstantApplication
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax OriginalFormulaCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)
open YesMetaZFC.Automation.ObjectSyntaxTransform (constant binary unary)

model_theorem constant_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4) (tag : Nat) (hr : (constant tag) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V : Fin m) ⟪smallModeNumeral⟫
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (constant tag) w r V).iff (OriginalFormulaLocalData.constant tag w n q)) :=
  OriginalFormulaArityApplications.constant_iff_of_mode_lt_four hZ modeIndex hSmall tag hr
    w mode depth parameter n q r V hw hm hc hv

end PPAC.Migration.Internal.SmallModeFormulaConstantApplication
