import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.Internal.SmallModeArgumentValuePoint

/-! 原Separation／Foundation在全部内部列表码上关闭成员归纳；不保留Earlier前提。 -/
namespace PPAC.Migration.Internal.SmallModeArgumentValueInduction
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentValueSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)

def matrix {m} (w mode depth parameter a b c d : Fin m) : Formula (m+1) :=
  property w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc c.castSucc d.castSucc (Fin.last m)

theorem matrix_pred {m j} (w mode depth parameter a b c d : Fin m) (ρ : Fin m → Fin j) (x : Fin j) :
    MinimalPredicates.pred (matrix w mode depth parameter a b c d) ρ x = property (ρ w) (ρ mode) (ρ depth) (ρ parameter) (ρ a) (ρ b) (ρ c) (ρ d) x := by
  simp only [matrix, MinimalPredicates.pred, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

source_theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b c d : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    : Derives Γ (BoundedInduction.progressive (matrix w mode depth parameter a b c d) id w) := by
  simp only [BoundedInduction.progressive, BoundedInduction.below, matrix_pred, paramsUp, id_eq]
  apply BoundedInductionRules.step hZ
  intro Δ hZ1 carry member prior
  move_facts carry with [hw => hw1, hm => hm1, hd => hd1, hp => hp1, hc => hc1, hpr => hpr1]
  exact raised_coords% (SmallModeArgumentValuePoint.property_from_earlier hZ1 modeIndex hSmall) 1 (w mode depth parameter a b c d) (Fin.last m) hw1 hm1 hd1 hp1 hc1 hpr1 prior

source_theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b c d : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc c.castSucc d.castSucc (Fin.last m)))) := by
  simpa only [BoundedInduction.holds, matrix_pred, paramsUp, id_eq] using BoundedInductionRules.close hZ (progressive hZ modeIndex hSmall w mode depth parameter a b c d hw hm hd hp hc hpr)

source_theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b c d n : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    (hn : Derives Γ (.mem n w)) : Derives Γ (property w mode depth parameter a b c d n) := by
  simpa only [matrix_pred, id_eq] using BoundedInductionRules.member hZ (progressive hZ modeIndex hSmall w mode depth parameter a b c d hw hm hd hp hc hpr) hn

source_theorem actual_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b c d n k : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    ⟪typedArgumentPromise⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n)) : Derives Γ (fiber w mode depth parameter k c d n) :=
  property_at w mode depth parameter a b c d n k
    (at_natural hZ modeIndex hSmall w mode depth parameter a b c d n hw hm hd hp hc hpr (.conjL (.conjL (.conjR (.conjR hL))))) hL

end PPAC.Migration.Internal.SmallModeArgumentValueInduction
