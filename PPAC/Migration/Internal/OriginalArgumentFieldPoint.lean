import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.OriginalArgumentConsFields
import PPAC.Migration.Internal.SmallModeArgumentFieldPoint

/-! 原Run₂逐字段正确性的实际Nil／Cons归纳步，源有类型范围保持全部内部索引。 -/
namespace PPAC.Migration.Internal.OriginalArgumentFieldPoint
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax OriginalArgumentFieldSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem nil_fields {m} {Γ : Context m} (w mode depth parameter k n q : Fin m) (hz : Derives Γ (empty k)) : Derives Γ (fields w mode depth parameter k n q) :=
  SmallModeArgumentFieldPoint.nil_fields w mode depth parameter k n q hz

theorem cons_from_earlier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b n k q h t H T : Fin m)
    (hw : Derives Γ (omega w))
    (he : Derives Γ (OriginalArgumentFieldSyntax.earlier w mode depth parameter a b n))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hC : Derives Γ (OriginalArgumentCaseSyntax.consData w mode depth parameter n q h t H T))
    : Derives Γ (fields w mode depth parameter k n q) :=
  SmallModeArgumentFieldPoint.cons_from_earlier hZ w mode depth parameter a b n k q h t H T hw he hL hC

source_theorem at_source_run {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter a b n k q : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (he : Derives Γ (OriginalArgumentFieldSyntax.earlier w mode depth parameter a b n))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n q))
    : Derives Γ (fields w mode depth parameter k n q) :=
  SmallModeArgumentFieldPoint.at_source_run hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b n k q hw hm hd hp he hL hr

source_theorem property_from_earlier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter a b n : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (he : Derives Γ (OriginalArgumentFieldSyntax.earlier w mode depth parameter a b n))
    : Derives Γ (property w mode depth parameter a b n) :=
  SmallModeArgumentFieldPoint.property_from_earlier hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b n hw hm hd hp he

end PPAC.Migration.Internal.OriginalArgumentFieldPoint
