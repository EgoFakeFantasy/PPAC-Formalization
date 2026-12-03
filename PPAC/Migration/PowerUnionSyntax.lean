import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.PowerValueCollection

/-! 历史输出幂集精确像的实际并，作为三元对象递推算子。 -/
namespace PPAC.Migration.PowerUnionSyntax
open Source SourceAlgebra SourceLogic PowerValueSyntax InsertSyntax

source_relation operation {m k} (a h y : Fin m) via r := ⟪∃ x, PowerValueSyntax.range(x, a, h) ∧ unionOf(y, x)⟫

source_relation existsOperation {m k} (a h : Fin m) via r := ⟪∃ x, operation(a, h, x)⟫

def matrix : Formula 3 := operation 0 1 2

theorem matrix_operator {m} (ρ : Fin 0 → Fin m) (a h y : Fin m) :
    OrdinalRecursionSyntax.operator matrix ρ a h y = operation a h y := by
  simp (disch := decide) only [OrdinalRecursionSyntax.operator, matrix, operation_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_operation {m} {Γ : Context m} (c a h y : Fin m)
    (hr : Derives Γ (PowerValueSyntax.range c a h)) (hu : Derives Γ (unionOf y c)) : Derives Γ (operation a h y) := by
  apply Derives.exI c
  simpa only [Formula.instantiate, Formula.rename, PowerValueSyntax.range_rename, unionOf_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hr hu
end PPAC.Migration.PowerUnionSyntax
