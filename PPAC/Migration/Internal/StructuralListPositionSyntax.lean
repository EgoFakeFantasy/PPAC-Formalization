import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListPositionArithmetic

/-! 全原迹位置的纯对象对应：内部r+k=l，实际旧边给真实tail第r值。 -/
namespace PPAC.Migration.Internal.StructuralListPositionSyntax
open Source SourceAlgebra SourceLogic GraphSyntax NaturalAdditionSyntax StructuralListProjectionSyntax

source_relation positions {m k} (w l f n r : Fin m) via s :=
  ⟪∀ u u1, (u ∈ w ∧ sum(w, r, u, l)) ∧ edge(f, u, u1) → iteration(false, w, n, r, u1)⟫

def matrix : Formula 5 := positions 0 1 2 3 4

theorem matrix_pred {m} (ρ : Fin 4 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = positions (ρ 0) (ρ 1) (ρ 2) (ρ 3) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, positions_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem at_position {m} {Γ : Context m} (w l f n r k y : Fin m) (hp : Derives Γ (positions w l f n r))
    (hk : Derives Γ (.mem k w)) (hs : Derives Γ (sum w r k l)) (hy : Derives Γ (edge f k y)) : Derives Γ (iteration false w n r y) := by
  have h : Derives Γ ((((Formula.mem k w).conj (sum w r k l)).conj (edge f k y)).imp (iteration false w n r y)) := by
    simpa only [positions, Formula.instantiate, Formula.rename, sum_rename, edge_rename, iteration_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE y (Derives.allE k hp)
  exact .impE h (.conjI (.conjI hk hs) hy)

def params {m} (w l f n : Fin m) : Fin 4 → Fin m := Fin.lastCases n (Fin.lastCases f (Source.SetLanguage.args2 w l))

theorem params_first {m} (w l f n : Fin m) : params w l f n 0 = w := by
  change Fin.lastCases n (Fin.lastCases f (Source.SetLanguage.args2 w l)) (0 : Fin 2).castSucc.castSucc = w
  simp only [Fin.lastCases_castSucc, PairSyntax.args2_first]

theorem params_length {m} (w l f n : Fin m) : params w l f n 1 = l := by
  change Fin.lastCases n (Fin.lastCases f (Source.SetLanguage.args2 w l)) (1 : Fin 2).castSucc.castSucc = l
  simp only [Fin.lastCases_castSucc, PairSyntax.args2_second]

theorem params_graph {m} (w l f n : Fin m) : params w l f n 2 = f := by
  change Fin.lastCases n (Fin.lastCases f (Source.SetLanguage.args2 w l)) (Fin.last 2).castSucc = f
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]

theorem params_code {m} (w l f n : Fin m) : params w l f n 3 = n := by
  change Fin.lastCases n (Fin.lastCases f (Source.SetLanguage.args2 w l)) (Fin.last 3) = n
  exact Fin.lastCases_last
end PPAC.Migration.Internal.StructuralListPositionSyntax
