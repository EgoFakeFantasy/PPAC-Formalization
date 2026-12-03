import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.HierarchyClosedInstances
import PPAC.Migration.ObjectOrdinalLeast

/-! 集合被实际层包含及属于某层的对象公式，覆盖全部内部集合。 -/
namespace PPAC.Migration.LayerCoverSyntax
open Source SourceAlgebra SourceLogic RestrictionSyntax OrdinalSyntax HierarchyLayerSyntax

source_relation contains {m k} (x a : Fin m) via r := ⟪∃ x1, layer(a, x1) ∧ subset(x, x1)⟫

source_relation atIndex {m k} (x a : Fin m) via r := ⟪ordinal(a) ∧ contains(x, a)⟫

source_relation cover {m k} (x : Fin m) via r := ⟪∃ x1, atIndex(x, x1)⟫

source_relation membersCovered {m k} (x : Fin m) via r := ⟪∀ u, u ∈ x → cover(u)⟫

def containsMatrix : Formula 2 := contains 0 1

def coverMatrix : Formula 1 := cover 0

theorem contains_pred {m} (x a : Fin m) :
    MinimalPredicates.pred containsMatrix (fun _ => x) a = contains x a := by
  simp (disch := decide) only [MinimalPredicates.pred, containsMatrix, contains_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem contains_property {m} (x a : Fin m) :
    OrdinalLeastSyntax.property containsMatrix (fun _ => x) a = atIndex x a := by
  simp only [OrdinalLeastSyntax.property, contains_pred, atIndex]

theorem contains_has {m} (x : Fin m) :
    OrdinalLeastSyntax.has containsMatrix (fun _ => x) = cover x := by
  simp only [OrdinalLeastSyntax.has, contains_property, cover]

theorem cover_pred {m} (ρ : Fin 0 → Fin m) (x : Fin m) : MinimalPredicates.pred coverMatrix ρ x = cover x := by
  simp (disch := decide) only [MinimalPredicates.pred, coverMatrix, cover_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem members_below {m} (ρ : Fin 0 → Fin m) (x : Fin m) :
    SetInductionSyntax.below coverMatrix ρ x = membersCovered x := by
  simp only [SetInductionSyntax.below, cover_pred, membersCovered]

theorem members_at {m} {Γ : Context m} (x y : Fin m) (hh : Derives Γ (membersCovered x)) :
    Derives Γ ((Formula.mem y x).imp (cover y)) := by
  have hi := Derives.allE y hh
  simpa only [Formula.instantiate, Formula.rename, cover_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem intro_contains {m} {Γ : Context m} (x a v : Fin m)
    (hl : Derives Γ (layer a v)) (hs : Derives Γ (subset x v)) : Derives Γ (contains x a) := by
  apply Derives.exI v
  simp only [Formula.instantiate, Formula.rename, layer_rename, subset_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hl hs

theorem intro_cover {m} {Γ : Context m} (x a v : Fin m)
    (ha : Derives Γ (ordinal a)) (hl : Derives Γ (layer a v)) (hs : Derives Γ (subset x v)) : Derives Γ (cover x) := by
  apply Derives.exI a
  simp only [Formula.instantiate, atIndex_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI ha (intro_contains x a v hl hs)
end PPAC.Migration.LayerCoverSyntax
