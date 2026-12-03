import PPAC.Migration.Internal.OriginalLookupDispatch

/-! 有限存在块逐原ex规则传输双条件；原后继搜索界的成员形式。 -/
namespace PPAC.Migration.Internal.HornApplicationBounds
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax HornExprBounds HornRuleSyntax HornApplicationSyntax

theorem existsMany_congr {m} {Γ : Context m} (n : Nat) (B C : Formula (m+n))
    (he : Derives (raisedContext n Γ) (B.iff C)) : Derives Γ ((existsMany n B).iff (existsMany n C)) := by
  induction n with
  | zero => exact he
  | succ n ih => exact ih (.ex B) (.ex C) (FormulaCodeCongruence.ex_congr he)

end PPAC.Migration.Internal.HornApplicationBounds
