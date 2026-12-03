import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalMultiplicationDistributive

/-! b=Succ(a)时，b*n=a*n+n的内部归纳矩阵。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationShiftSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax NaturalAdditionSyntax
open NaturalMultiplicationSyntax (product product_rename)

source_relation property {m k} (w a b n : Fin m) via r :=
  ⟪∀ u u1, product(w, a, n, u) → sum(w, u, n, u1) → product(w, b, n, u1)⟫
def matrix : Formula 4 := property 0 1 2 3

theorem matrix_pred {m} (ρ : Fin 3 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) (ρ 2) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem property_at {m} {Γ : Context m} (w a b n p r : Fin m) (hi : Derives Γ (property w a b n))
    (hp : Derives Γ (product w a n p)) (hr : Derives Γ (sum w p n r)) : Derives Γ (product w b n r) := by
  have hp' := Derives.allE r (Derives.allE p hi)
  have h : Derives Γ ((product w a n p).imp ((sum w p n r).imp (product w b n r))) := by
    simpa only [property, Formula.instantiate, Formula.rename, product_rename, sum_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp'
  exact .impE (.impE h hp) hr
end PPAC.Migration.Internal.NaturalMultiplicationShiftSyntax
