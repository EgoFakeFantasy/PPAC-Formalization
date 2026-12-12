import PPAC.Migration.Internal.OriginalArgumentOutputUnique
import PPAC.Migration.Internal.SmallModeArgumentValueConstruct

/-! 原Run₂实际值的Nil／Cons对象构造和内部存在见证；唯一性覆盖所有候选。 -/
namespace PPAC.Migration.Internal.OriginalArgumentValueConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem nil_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter k c d n q : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    ⟪emptyArgumentContext⟫
    (hq : Derives Γ (StructuralListSyntax.nilCode w q))
    : Derives Γ (value w mode depth parameter k c d n q) :=
  SmallModeArgumentValueConstruct.nil_value hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter k c d n q hw hm hd hp hz hctx hn hq

source_theorem cons_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter ell k c d n q h t H T : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (hs : Derives Γ (successor k ell))
    ⟪consInputAndOutputValues⟫
    : Derives Γ (value w mode depth parameter k c d n q) :=
  SmallModeArgumentValueConstruct.cons_value hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter ell k c d n q h t H T hw hm hd hp hs hci hco hh ht

source_theorem nil_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter k c d n : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    ⟪emptyArgumentContext⟫
    : Derives Γ (fiber w mode depth parameter k c d n) :=
  SmallModeArgumentValueConstruct.nil_fiber hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter k c d n hw hm hd hp hz hctx hn

source_theorem cons_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter ell k c d n h t H T : Fin m)
    ⟪originalArgumentRecursionInputs⟫
    (hs : Derives Γ (successor k ell))
    (hci : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hh : Derives Γ (OriginalNumericTermValueSyntax.value w mode depth parameter c d h H))
    (ht : Derives Γ (OriginalArgumentValueSyntax.value w mode depth parameter ell c d t T))
    : Derives Γ (fiber w mode depth parameter k c d n) :=
  SmallModeArgumentValueConstruct.cons_fiber hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter ell k c d n h t H T hw hm hd hp hs hci hh ht

end PPAC.Migration.Internal.OriginalArgumentValueConstruct
