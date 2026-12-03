import PPAC.Migration.Internal.RawCodeProjectionBounds
import PPAC.Migration.Internal.RawCodeGetLaws

/-! get值不超过自然种子的全输入／全输出内部索引归纳矩阵；不改变实际执行定义。 -/
namespace PPAC.Migration.Internal.RawCodeGetBoundsSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

def point {m} (w x i y : Fin m) : Formula m := ((Formula.mem x w).conj (RawCodeGetSyntax.get w x i y)).imp
  (NaturalAdditionBounds.below y x)

def correct {m} (w i : Fin m) : Formula m := .all (.all
  (point w.castSucc.castSucc (Fin.last m).castSucc i.castSucc.castSucc (Fin.last (m+1))))

def matrix : Formula 2 := correct 0 1

derive_rename point {m l} (w x i y) with ρ using [Formula.rename, RawCodeGetSyntax.get_rename, NaturalAdditionBounds.below_rename]

derive_rename correct {m l} (w i) with ρ using
  [Formula.rename, point_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (i : Fin m) : MinimalPredicates.pred matrix ρ i = correct (ρ 0) i := by
  have h0 : Fin.lastCases i ρ (0 : Fin 2) = ρ 0 := by
    change Fin.lastCases i ρ (0 : Fin 1).castSucc = ρ 0
    exact Fin.lastCases_castSucc _
  have h1 : Fin.lastCases i ρ (1 : Fin 2) = i := by
    change Fin.lastCases i ρ (Fin.last 1) = i
    exact Fin.lastCases_last
  simp only [MinimalPredicates.pred, matrix, correct_rename, h0, h1]

theorem at_value {m} {Γ : Context m} (w i x y : Fin m) (hc : Derives Γ (correct w i)) : Derives Γ (point w x i y) := by
  have h0 := Derives.allE x hc
  have h1 := Derives.allE y h0
  simpa only [correct, Formula.instantiate, Formula.rename, point_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h1

end PPAC.Migration.Internal.RawCodeGetBoundsSyntax
