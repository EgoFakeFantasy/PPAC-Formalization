import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.HornLookupSoundPoint

/-! 原Foundation及Separation在内部ω上关闭任意闭合轨迹的可靠性，不要求外部有限或标准。 -/
namespace PPAC.Migration.Internal.HornLookupSoundInduction
open Source SourceAlgebra SourceLogic OmegaSyntax HornLookupSoundSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

def matrix : Formula 3 := property (0 : Fin 2).castSucc (1 : Fin 2).castSucc (Fin.last 2)

source_relation curried {m k} (w R n : Fin m) via ρ := ⟪∀ u, u ∈ w → u ∈ n → property(w, R, u)⟫

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) x := by
  simp only [matrix, MinimalPredicates.pred, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem earlier_of_curried {m} {Γ : Context m} (w R n : Fin m) (hc : Derives Γ (curried w R n)) : Derives Γ (earlier w R n) := by
  exact BoundedInductionRules.join_guards hc

theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 2 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hc : Derives Γ (closed (ρ 0) (ρ 1))) :
    Derives Γ (BoundedInduction.progressive matrix ρ (ρ 0)) := by
  simp only [BoundedInduction.progressive, BoundedInduction.below, matrix_pred, paramsUp]
  apply BoundedInductionRules.step hZ
  intro Δ hZ1 carry member prior
  move_facts carry with [hw => hw1, hc => hc1]
  have he := earlier_of_curried (ρ 0).castSucc (ρ 1).castSucc (Fin.last m) prior
  exact HornLookupSoundPoint.property_from_earlier hZ1 _ _ _ hw1 hc1 he

theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 2 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hc : Derives Γ (closed (ρ 0) (ρ 1))) :
    Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp (property (ρ 0).castSucc (ρ 1).castSucc (Fin.last m)))) := by
  simpa only [BoundedInduction.holds, matrix_pred, paramsUp] using BoundedInductionRules.close hZ (progressive hZ ρ hw hc)

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (closed w R)) (hn : Derives Γ (.mem n w)) : Derives Γ (property w R n) := by
  have step := progressive hZ (Source.SetLanguage.args2 w R)
    (by simpa only [PairSyntax.args2_first] using hw)
    (by simpa only [PairSyntax.args2_first, PairSyntax.args2_second] using hc)
  simpa only [matrix_pred, PairSyntax.args2_first, PairSyntax.args2_second] using
    BoundedInductionRules.member hZ step hn

theorem sound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R n i y r : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (closed w R)) (hr : Derives Γ (HornLookupRowSyntax.row w n i y r))
    (hm : Derives Γ (.mem r R)) : Derives Γ (LookupTableExecutionSyntax.executed w n i y) :=
  property_at w R n i y r (at_natural hZ w R n hw hc (.conjL (HornLookupRowSyntax.naturals hZ w n i y r hw hr))) hr hm

end PPAC.Migration.Internal.HornLookupSoundInduction
