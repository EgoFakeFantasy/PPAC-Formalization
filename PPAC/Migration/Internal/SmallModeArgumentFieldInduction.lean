import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.Internal.SmallModeArgumentFieldPoint

/-! 原Separation／Foundation关闭原Run₂全部内部索引的字段正确性归纳。 -/
namespace PPAC.Migration.Internal.SmallModeArgumentFieldInduction
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalArgumentFieldSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)

def matrix {m} (w mode depth parameter a b : Fin m) : Formula (m+1) :=
  property w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc (Fin.last m)

theorem matrix_pred {m j} (w mode depth parameter a b : Fin m) (ρ : Fin m → Fin j) (x : Fin j) :
    MinimalPredicates.pred (matrix w mode depth parameter a b) ρ x = property (ρ w) (ρ mode) (ρ depth) (ρ parameter) (ρ a) (ρ b) x := by
  simp only [matrix, MinimalPredicates.pred, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

source_theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    : Derives Γ (BoundedInduction.progressive (matrix w mode depth parameter a b) id w) := by
  simp only [BoundedInduction.progressive, BoundedInduction.below, matrix_pred, paramsUp, id_eq]
  apply BoundedInductionRules.step hZ
  intro Δ hZ1 carry member prior
  move_facts carry with [hw => hw1, hm => hm1, hd => hd1, hp => hp1]
  exact raised_coords% (SmallModeArgumentFieldPoint.property_from_earlier hZ1 modeIndex hSmall) 1 (w mode depth parameter a b) (Fin.last m) hw1 hm1 hd1 hp1 prior

source_theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc mode.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc (Fin.last m)))) := by
  simpa only [BoundedInduction.holds, matrix_pred, paramsUp, id_eq] using BoundedInductionRules.close hZ (progressive hZ modeIndex hSmall w mode depth parameter a b hw hm hd hp)

source_theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b n : Fin m)
    ⟪smallModeArgumentRecursionInputs⟫
    (hn : Derives Γ (.mem n w)) : Derives Γ (property w mode depth parameter a b n) := by
  simpa only [matrix_pred, id_eq] using BoundedInductionRules.member hZ (progressive hZ modeIndex hSmall w mode depth parameter a b hw hm hd hp) hn

model_theorem actual_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4)
    (w mode depth parameter a b n k q : Fin m) ⟪smallArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n q)) : Derives Γ (fields w mode depth parameter k n q) :=
  property_at w mode depth parameter a b n k q
    (at_natural hZ modeIndex hSmall w mode depth parameter a b n hw hm hd hp (.conjL (.conjL (.conjR (.conjR hL))))) hL hr

end PPAC.Migration.Internal.SmallModeArgumentFieldInduction
