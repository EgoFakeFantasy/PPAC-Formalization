import PPAC.Migration.Internal.OriginalArgumentHeadTailFiber
import PPAC.Migration.Internal.SmallModeArgumentValuePoint

/-! 从真实较小尾码的归纳性质和实际头Promise取得父列表唯一输出。 -/
namespace PPAC.Migration.Internal.OriginalArgumentValuePoint
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax OriginalArgumentValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem cons_from_earlier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter a b c d n k h t : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (hpr : Derives Γ (OriginalNumericTermValueSyntax.promise w mode depth parameter a b c d))
    (he : Derives Γ (OriginalArgumentValueSyntax.earlier w mode depth parameter a b c d n))
    (hhN : Derives Γ (Formula.mem h w))
    (htN : Derives Γ (Formula.mem t w))
    (hci : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hparts : Derives Γ (TypedArgumentListElimination.consParts w k a b h t))
    : Derives Γ (fiber w mode depth parameter k c d n) :=
  SmallModeArgumentValuePoint.cons_from_earlier hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b c d n k h t hw hm hd hp hpr he hhN htN hci hparts

source_theorem at_source_list {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter a b c d n k : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    (he : Derives Γ (OriginalArgumentValueSyntax.earlier w mode depth parameter a b c d n))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ (fiber w mode depth parameter k c d n) :=
  SmallModeArgumentValuePoint.at_source_list hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b c d n k hw hm hd hp hc hpr he hL

source_theorem property_from_earlier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter a b c d n : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    (he : Derives Γ (OriginalArgumentValueSyntax.earlier w mode depth parameter a b c d n))
    : Derives Γ (property w mode depth parameter a b c d n) :=
  SmallModeArgumentValuePoint.property_from_earlier hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b c d n hw hm hd hp hc hpr he

end PPAC.Migration.Internal.OriginalArgumentValuePoint
