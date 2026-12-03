import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListFieldCons

/-! 原Kuratowski索引对与原Replacement精确像；图必须实际包含全部且仅有字段索引对。 -/
namespace PPAC.Migration.Internal.StructuralListFieldPairSyntax
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax StructuralListFieldSyntax

source_relation entry {m k} (w n i p : Fin m) via s := ⟪∃ x, field(w, n, i, x) ∧ ordered(p, i, x)⟫

source_relation existsEntry {m k} (w n i : Fin m) via s := ⟪∃ x, entry(w, n, i, x)⟫

source_relation pairFiber {m k} (w n i : Fin m) via s :=
  ⟪∃ x, entry(w, n, i, x) ∧ (∀ u, entry(w, n, i, u) → u = x)⟫

def matrix : Formula 4 := entry 0 1 2 3

source_relation image {m k} (w n l p : Fin m) via s := ⟪∃ x, x ∈ l ∧ entry(w, n, x, p)⟫

source_relation graph {m k} (w n l g : Fin m) via s := ⟪∀ u, u ∈ g ↔ image(w, n, l, u)⟫

def existsGraph {m} (w n l : Fin m) : Formula m := .ex (graph w.castSucc n.castSucc l.castSucc (Fin.last m))

theorem matrix_rel {m} (ρ : Fin 2 → Fin m) (i p : Fin m) : ReplacementPredicates.rel matrix ρ i p = entry (ρ 0) (ρ 1) i p := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, entry_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem matrix_fiber {m} (ρ : Fin 2 → Fin m) (i : Fin m) : ReplacementPredicates.fiber matrix ρ i = pairFiber (ρ 0) (ρ 1) i := by
  simp only [ReplacementPredicates.fiber, ReplacementPredicates.unique, matrix_rel, ReplacementPredicates.paramsUp, pairFiber]

theorem matrix_graph {m} (ρ : Fin 2 → Fin m) (l g : Fin m) : ReplacementPredicates.exactImage matrix ρ l g = graph (ρ 0) (ρ 1) l g := by
  simp only [ReplacementPredicates.exactImage, ReplacementPredicates.image, matrix_rel, ReplacementPredicates.paramsUp, graph, image]

theorem intro_entry {m} {Γ : Context m} (w n i p y : Fin m) (hf : Derives Γ (field w n i y))
    (hp : Derives Γ (ordered p i y)) : Derives Γ (entry w n i p) := by
  apply Derives.exI y
  simp only [Formula.instantiate, Formula.rename, field_rename, ordered_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hf hp

theorem intro_existsEntry {m} {Γ : Context m} (w n i p : Fin m) (hp : Derives Γ (entry w n i p)) : Derives Γ (existsEntry w n i) := by
  apply Derives.exI p
  simpa only [Formula.instantiate, entry_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hp

theorem intro_image {m} {Γ : Context m} (w n l p i : Fin m) (hi : Derives Γ (.mem i l))
    (hp : Derives Γ (entry w n i p)) : Derives Γ (image w n l p) := by
  apply Derives.exI i
  simp only [Formula.instantiate, Formula.rename, entry_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hi hp

theorem graph_at {m} {Γ : Context m} (w n l g p : Fin m) (hg : Derives Γ (graph w n l g)) :
    Derives Γ ((Formula.mem p g).iff (image w n l p)) := by
  simpa only [graph, Formula.instantiate, Formula.rename, image_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE p hg
end PPAC.Migration.Internal.StructuralListFieldPairSyntax
