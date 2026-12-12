import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.Internal.LookupTableCorrectnessPoint

/-! 原 Foundation/Separation 关闭任意内部公式码的全部内部索引的查找程序对应归纳。 -/
namespace PPAC.Migration.Internal.LookupTableCorrectnessInduction
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax LookupTableCorrectnessSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs BoundedCourse.matrix []

theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (BoundedInduction.progressive matrix (fun _ : Fin 1 => w) w) := by
  simp only [BoundedInduction.progressive, BoundedInduction.below, matrix_pred, paramsUp]
  apply BoundedInductionRules.step hZ
  intro Δ hZ1 carry member prior
  move_facts carry with [hw => hw1 : omega_rename]
  have he := earlier_of_curried w.castSucc (Fin.last m) prior
  exact LookupTableCorrectnessPoint.property_from_earlier hZ1 w.castSucc (Fin.last m) hw1 member he

use_formula_proofs BoundedCourse.close []


theorem execution_iff_at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hi : Derives Γ (.mem i w)) :
    Derives Γ ((LookupTableExecutionSyntax.executed w n i y).iff (StrictLookupSyntax.returned w n i y)) :=
  property_at w n i y (at_natural hZ w n hw hn) hi

end PPAC.Migration.Internal.LookupTableCorrectnessInduction
