import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectionGetZeroIndex

/-! 内部索引归纳的全输入／全输出正确性公式；该公式不进入独立get接受定义。 -/
namespace PPAC.Migration.Internal.ProjectionGetInductionSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

source_relation point {m l} (w x i y : Fin m) via ρ :=
  ⟪ProjectionTraceSyntax.get(w, x, i, y) ↔ x ∈ w ∧ RawCodeGetSyntax.get(w, x, i, y)⟫

source_relation correct {m l} (w i : Fin m) via ρ := ⟪∀ u u1, point(w, u, i, u1)⟫

def matrix : Formula 2 := correct 0 1

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (i : Fin m) : MinimalPredicates.pred matrix ρ i = correct (ρ 0) i := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, correct_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem at_value {m} {Γ : Context m} (w i x y : Fin m) (hc : Derives Γ (correct w i)) : Derives Γ (point w x i y) := by
  have h0 := Derives.allE x hc
  have h1 := Derives.allE y h0
  simpa only [correct, Formula.instantiate, Formula.rename, point_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h1

theorem index_subst {m} {Γ : Context m} (w i j : Fin m) (he : Derives Γ (.equal i j))
    (hi : Derives Γ (correct w i)) : Derives Γ (correct w j) := by
  have hin : Derives Γ ((correct w.castSucc (Fin.last m)).instantiate i) := by
    simpa only [Formula.instantiate, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
  have ho := Derives.eqSubst (correct w.castSucc (Fin.last m)) he hin
  simpa only [Formula.instantiate, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

end PPAC.Migration.Internal.ProjectionGetInductionSyntax
