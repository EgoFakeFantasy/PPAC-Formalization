import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.RawCodeIterationTransport

/-! 两条真实投影轨迹在同一内部自然索引上的步关系；归纳矩阵仅为纯对象公式。 -/
namespace PPAC.Migration.Internal.RawCodeShiftSyntax
open Source SourceAlgebra SourceLogic RawCodeProjectionSyntax

source_relation coupled {m k} (head : Bool) (w a b r : Fin m) via s :=
  ⟪∀ u u1, iteration(head, w, a, r, u) → iteration(head, w, b, r, u1) → step(head, w, u, u1)⟫

def matrix (head : Bool) : Formula 4 := coupled head 0 1 2 3

theorem matrix_pred {m} (head : Bool) (ρ : Fin 3 → Fin m) (x : Fin m) :
    MinimalPredicates.pred (matrix head) ρ x = coupled head (ρ 0) (ρ 1) (ρ 2) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, coupled_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

formula_proofs RawCodeShiftSyntax.at_values {
theorem at_values {m} {Γ : Context m} (head : Bool) (w a b r u v : Fin m)
    (hc : Derives Γ (coupled head w a b r)) (hu : Derives Γ (iteration head w a r u))
    (hv : Derives Γ (iteration head w b r v)) : Derives Γ (step head w u v) := by
  have h : Derives Γ ((iteration head w a r u).imp ((iteration head w b r v).imp (step head w u v))) := by
    simpa only [coupled, Formula.instantiate, Formula.rename, iteration_rename, step_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE v (Derives.allE u hc)
  exact .impE (.impE h hu) hv
}
end PPAC.Migration.Internal.RawCodeShiftSyntax
