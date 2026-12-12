import PPAC.Migration.Internal.OriginalArgumentValueConstruct
import PPAC.Migration.Internal.SmallModeArgumentHeadTailFiber

/-! 实际头Promise与实际尾Fiber经原存在量词消去组装为父列表Fiber。 -/
namespace PPAC.Migration.Internal.OriginalArgumentHeadTailFiber
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem cons_from_fibers {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter ell k a b c d n h t : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (hs : Derives Γ (successor k ell))
    (hci : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hh : Derives Γ (SyntaxTermSyntax.term w a b h))
    (hpromise : Derives Γ (OriginalNumericTermValueSyntax.promise w mode depth parameter a b c d))
    (ht : Derives Γ (OriginalArgumentValueSyntax.fiber w mode depth parameter ell c d t))
    : Derives Γ (fiber w mode depth parameter k c d n) :=
  SmallModeArgumentHeadTailFiber.cons_from_fibers hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter ell k a b c d n h t hw hm hd hp hs hci hh hpromise ht

end PPAC.Migration.Internal.OriginalArgumentHeadTailFiber
