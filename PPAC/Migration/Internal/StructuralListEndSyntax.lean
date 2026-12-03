import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListShift

/-! 原构造迹长度与实际tail递归终端的纯公式合同。 -/
namespace PPAC.Migration.Internal.StructuralListEndSyntax
open Source SourceAlgebra SourceLogic StructuralListProjectionSyntax StructuralListLengthSyntax

source_relation ends {m k} (w n : Fin m) via s :=
  ⟪∀ u u1, hasLength(w, n, u) → iteration(false, w, n, u, u1) → StructuralListSyntax.nilCode(w, u1)⟫

def matrix : Formula 2 := ends 0 1

source_relation earlier {m k} (w n : Fin m) via s := ⟪∀ u, u ∈ w → u ∈ n → ends(w, u)⟫

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = ends (ρ 0) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, ends_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem at_values {m} {Γ : Context m} (w n l y : Fin m) (he : Derives Γ (ends w n))
    (hl : Derives Γ (hasLength w n l)) (hy : Derives Γ (iteration false w n l y)) : Derives Γ (StructuralListSyntax.nilCode w y) := by
  have h : Derives Γ ((hasLength w n l).imp ((iteration false w n l y).imp (StructuralListSyntax.nilCode w y))) := by
    simpa only [ends, Formula.instantiate, Formula.rename, hasLength_rename, iteration_rename, StructuralListSyntax.nilCode_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE y (Derives.allE l he)
  exact .impE (.impE h hl) hy

theorem earlier_at {m} {Γ : Context m} (w n t : Fin m) (he : Derives Γ (earlier w n))
    (ht : Derives Γ (.mem t w)) (hb : Derives Γ (.mem t n)) : Derives Γ (ends w t) := by
  have h : Derives Γ ((Formula.mem t w).imp ((Formula.mem t n).imp (ends w t))) := by
    simpa only [earlier, Formula.instantiate, Formula.rename, ends_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE t he
  exact .impE (.impE h ht) hb
end PPAC.Migration.Internal.StructuralListEndSyntax
