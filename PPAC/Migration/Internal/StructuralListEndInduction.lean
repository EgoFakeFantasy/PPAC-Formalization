import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.Internal.StructuralListEndStep

/-! 在内部ω上沿原严格尾码界作成员归纳，实际长度处的真实tail求值均为Nil。 -/
namespace PPAC.Migration.Internal.StructuralListEndInduction
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListLengthSyntax StructuralListProjectionSyntax StructuralListEndSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs StructuralListLengthUnique.property_from_earlier [
  property_from_earlier => ends_from_earlier, property => ends,
  unique_step => StructuralListEndStep.code_step]

theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (BoundedInduction.progressive StructuralListEndSyntax.matrix (fun _ : Fin 1 => w) w) := by
  simp only [BoundedInduction.progressive, BoundedInduction.below, StructuralListEndSyntax.matrix_pred, paramsUp]
  apply BoundedInductionRules.step hZ
  intro Δ hZ1 carry member prior
  move_facts carry with [hw => hw1 : omega_rename]
  exact ends_from_earlier hZ1 _ _ hw1 prior

theorem all_ends {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (ends w.castSucc (Fin.last m)))) := by
  simpa only [BoundedInduction.holds, StructuralListEndSyntax.matrix_pred, paramsUp] using BoundedInductionRules.close hZ (progressive hZ w hw)

theorem at_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (ends w n) := by
  simpa only [StructuralListEndSyntax.matrix_pred] using BoundedInductionRules.member hZ (progressive hZ w hw) hn

theorem terminal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n l y : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (hasLength w n l))
    (hy : Derives Γ (iteration false w n l y)) : Derives Γ (StructuralListSyntax.nilCode w y) :=
  at_values w n l y (at_code hZ w n hw (StructuralListLengthBasic.code_member w n l hl)) hl hy
end PPAC.Migration.Internal.StructuralListEndInduction
