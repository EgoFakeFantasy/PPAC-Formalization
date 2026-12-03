import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.PowerSetLogic

/-! 按完整历史图逐输入取得实际输出的幂集；原Replacement矩阵和精确值域。 -/
namespace PPAC.Migration.PowerValueSyntax
open Source SourceAlgebra SourceLogic GraphSyntax PowerSetSyntax
open ReplacementPredicates (paramsUp)

source_relation value {m k} (h b w : Fin m) via r := ⟪∃ x, edge(h, b, x) ∧ powerOf(w, x)⟫

source_relation valueExists {m k} (h b : Fin m) via r := ⟪∃ x, value(h, b, x)⟫

source_relation uniqueValue {m k} (h b w : Fin m) via r := ⟪∀ u, value(h, b, u) → u = w⟫

source_relation fiber {m k} (h b : Fin m) via r := ⟪∃ x, value(h, b, x) ∧ uniqueValue(h, b, x)⟫

source_relation image {m k} (a h w : Fin m) via r := ⟪∃ x, x ∈ a ∧ value(h, x, w)⟫

source_relation range {m k} (c a h : Fin m) via r := ⟪∀ u, u ∈ c ↔ image(a, h, u)⟫

def rangeExists {m} (a h : Fin m) : Formula m := .ex (range (Fin.last m) a.castSucc h.castSucc)

def matrix : Formula 3 := value 0 1 2






theorem intro_value {m} {Γ : Context m} (h b v w : Fin m)
    (he : Derives Γ (edge h b v)) (hp : Derives Γ (powerOf w v)) : Derives Γ (value h b w) := by
  apply Derives.exI v
  simpa only [Formula.instantiate, Formula.rename, edge_rename, powerOf_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI he hp

theorem range_at {m} {Γ : Context m} (c a h w : Fin m) (hr : Derives Γ (range c a h)) :
    Derives Γ ((Formula.mem w c).iff (image a h w)) := by
  have hi := Derives.allE w hr
  simpa only [Formula.instantiate, Formula.rename, image_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem matrix_rel {m} (ρ : Fin 1 → Fin m) (b w : Fin m) :
    ReplacementPredicates.rel matrix ρ b w = value (ρ 0) b w := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, value_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem matrix_fiber {m} (ρ : Fin 1 → Fin m) (b : Fin m) :
    ReplacementPredicates.fiber matrix ρ b = fiber (ρ 0) b := by
  simp only [ReplacementPredicates.fiber, ReplacementPredicates.unique, matrix_rel, paramsUp, fiber, uniqueValue]

theorem matrix_image {m} (ρ : Fin 1 → Fin m) (a w : Fin m) :
    ReplacementPredicates.image matrix ρ a w = image a (ρ 0) w := by
  simp only [ReplacementPredicates.image, matrix_rel, paramsUp, image]

theorem matrix_range {m} (ρ : Fin 1 → Fin m) (a c : Fin m) :
    ReplacementPredicates.exactImage matrix ρ a c = range c a (ρ 0) := by
  simp only [ReplacementPredicates.exactImage, matrix_image, paramsUp, range]
end PPAC.Migration.PowerValueSyntax
