import PPAC.Migration.Internal.RawCodeShiftInduction
import PPAC.Migration.Internal.StructuralListShiftStep

/-! 两条真实轨迹的同索引步关系覆盖全部内部ω；原Separation归纳实例实际消去。 -/
namespace PPAC.Migration.Internal.StructuralListShiftInduction
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListShiftSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (head : Bool) (ρ : Fin 3 → Fin m)
    (hab : Derives Γ (step head (ρ 0) (ρ 1) (ρ 2))) :
    Derives Γ (OmegaInductionSyntax.base (StructuralListShiftSyntax.matrix head) ρ) := by
  simp only [OmegaInductionSyntax.base, StructuralListShiftSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hab => hab1 : step_rename]
  exact StructuralListShiftStep.coupled_empty head _ _ _ _ zero hab1

use_formula_proofs RawCodeShiftInduction.step [RawCodeShiftStep => StructuralListShiftStep,
  RawCodeShiftSyntax => StructuralListShiftSyntax]

theorem all_coupled {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hab : Derives Γ (StructuralListProjectionSyntax.step head (ρ 0) (ρ 1) (ρ 2))) :
    Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp
      (coupled head (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (Fin.last m)))) := by
  have hi := ZFArithmetic.induction hZ _ _ _ hw (base head ρ hab) (step hZ head ρ hw)
  simpa only [OmegaInductionSyntax.holds, StructuralListShiftSyntax.matrix_pred, paramsUp] using hi

use_formula_proofs RawCodeShiftInduction.at_index [
  RawCodeProjectionSyntax => StructuralListProjectionSyntax]
end PPAC.Migration.Internal.StructuralListShiftInduction
