import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ObjectOmega

/-! 对象ω的后继分解与传递性质；所有变量仍是内部集合。 -/
namespace PPAC.Migration.OmegaStructureSyntax
open Source SourceAlgebra OmegaSyntax RestrictionSyntax MinimalPredicates

source_relation predecessor {m k} (w x : Fin m) via r := ⟪∃ x1, x1 ∈ w ∧ successor(x, x1)⟫

source_relation split {m k} (w x : Fin m) via r := ⟪empty(x) ∨ predecessor(w, x)⟫

source_relation transitive {m k} (x : Fin m) via r := ⟪∀ u, u ∈ x → subset(u, x)⟫

def splitMatrix : Formula 2 := split 0 1

def subsetMatrix : Formula 2 := subset 1 0

def transitiveMatrix : Formula 1 := transitive 0

theorem split_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : pred splitMatrix ρ x = split (ρ 0) x := by
  simp (disch := decide) only [pred, splitMatrix, split_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem subset_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : pred subsetMatrix ρ x = subset x (ρ 0) := by
  simp (disch := decide) only [pred, subsetMatrix, subset_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem transitive_pred {m} (ρ : Fin 0 → Fin m) (x : Fin m) : pred transitiveMatrix ρ x = transitive x := by
  simp (disch := decide) only [pred, transitiveMatrix, transitive_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem transitive_at {m} {Γ : Context m} (x y : Fin m) (h : Derives Γ (transitive x)) :
    Derives Γ ((Formula.mem y x).imp (subset y x)) := by
  have hi := Derives.allE y h
  simpa only [Formula.instantiate, Formula.rename, subset_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem predecessor_intro {m} {Γ : Context m} (w s x : Fin m)
    (hx : Derives Γ (.mem x w)) (hs : Derives Γ (successor s x)) : Derives Γ (predecessor w s) := by
  apply Derives.exI x
  simpa only [Formula.instantiate, Formula.rename, successor_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hx hs
end PPAC.Migration.OmegaStructureSyntax
