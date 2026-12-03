import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.NaturalAdditionReassociation

/-! 固定实际a*b=p，在内部n上归纳a*(b+n)=p+a*n。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationDistributiveSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax NaturalAdditionSyntax
open NaturalMultiplicationSyntax (product product_rename)

source_relation property {m k} (w a b p n : Fin m) via r :=
  ⟪∀ u u1 u2, sum(w, b, n, u) → product(w, a, n, u1) → sum(w, p, u1, u2) → product(w, a, u, u2)⟫
def matrix : Formula 5 := property 0 1 2 3 4

theorem matrix_pred {m} (ρ : Fin 4 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) (ρ 1) (ρ 2) (ρ 3) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, property_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem property_at {m} {Γ : Context m} (w a b p n d q r : Fin m) (hi : Derives Γ (property w a b p n))
    (hd : Derives Γ (sum w b n d)) (hq : Derives Γ (product w a n q)) (hr : Derives Γ (sum w p q r)) : Derives Γ (product w a d r) := by
  have hp := Derives.allE r (Derives.allE q (Derives.allE d hi))
  have h : Derives Γ ((sum w b n d).imp ((product w a n q).imp ((sum w p q r).imp (product w a d r)))) := by
    simpa only [property, Formula.instantiate, Formula.rename, sum_rename, product_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp
  exact .impE (.impE (.impE h hd) hq) hr
end PPAC.Migration.Internal.NaturalMultiplicationDistributiveSyntax
