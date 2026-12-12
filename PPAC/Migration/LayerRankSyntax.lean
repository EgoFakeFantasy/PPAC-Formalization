import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.LayerCoverSyntax

/-! 最小包含层索引是实际秩关系；唯一纤维和原Replacement矩阵精确对应。 -/
namespace PPAC.Migration.LayerRankSyntax
open Source SourceAlgebra SourceLogic LayerCoverSyntax

source_relation rank {m k} (x a : Fin m) via r := OrdinalLeastSyntax.least containsMatrix (fun _ => x) a
  naturality_by simp only [rank, OrdinalLeastSyntax.least_rename]

source_relation uniqueRank {m k} (x a : Fin m) via r := ⟪∀ y, (rank(x, y) → y = a)⟫

source_relation fiber {m k} (x : Fin m) via r := ⟪∃ y, (rank(x, y) ∧ uniqueRank(x, y))⟫

def matrix : Formula 2 := rank 0 1

source_relation image {m k} (x a : Fin m) via r := ⟪∃ y, (y ∈ x ∧ rank(y, a))⟫

source_relation range {m k} (c x : Fin m) via r := ⟪∀ y, (y ∈ c ↔ image(x, y))⟫

def rangeExists {m} (x : Fin m) : Formula m := .ex (range (Fin.last m) x.castSucc)

theorem least_fiber {m} (x : Fin m) :
    OrdinalLeastSyntax.fiber containsMatrix (fun _ => x) = fiber x := by
  simp only [OrdinalLeastSyntax.fiber, OrdinalLeastSyntax.uniqueLeast,
    rank, fiber, uniqueRank]

theorem rank_property {m} {Γ : Context m} (x a : Fin m) (hr : Derives Γ (rank x a)) : Derives Γ (atIndex x a) := by
  simpa only [contains_property] using Derives.conjL hr

theorem matrix_rel {m} (ρ : Fin 0 → Fin m) (x a : Fin m) :
    ReplacementPredicates.rel matrix ρ x a = rank x a := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, rank_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem matrix_fiber {m} (ρ : Fin 0 → Fin m) (x : Fin m) :
    ReplacementPredicates.fiber matrix ρ x = fiber x := by
  simp only [ReplacementPredicates.fiber, ReplacementPredicates.unique, matrix_rel, fiber, uniqueRank]

theorem matrix_image {m} (ρ : Fin 0 → Fin m) (x a : Fin m) :
    ReplacementPredicates.image matrix ρ x a = image x a := by
  simp only [ReplacementPredicates.image, matrix_rel, image]

theorem matrix_range {m} (ρ : Fin 0 → Fin m) (x c : Fin m) :
    ReplacementPredicates.exactImage matrix ρ x c = range c x := by
  simp only [ReplacementPredicates.exactImage, matrix_image, range]

theorem range_at {m} {Γ : Context m} (c x a : Fin m) (hr : Derives Γ (range c x)) :
    Derives Γ ((Formula.mem a c).iff (image x a)) := by
  have hi := Derives.allE a hr
  simpa only [Formula.instantiate, Formula.rename, image_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem intro_image {m} {Γ : Context m} (x a y : Fin m)
    (hy : Derives Γ (.mem y x)) (hr : Derives Γ (rank y a)) : Derives Γ (image x a) := by
  apply Derives.exI y
  simp only [Formula.instantiate, Formula.rename, rank_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hy hr
end PPAC.Migration.LayerRankSyntax
