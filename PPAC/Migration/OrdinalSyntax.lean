import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GlobalMinimal

/-! 原Source.ordinal的严格纯对象展开；内部良序量化全部内部非空子集。 -/
namespace PPAC.Migration.OrdinalSyntax
open Source SourceAlgebra RestrictionSyntax

source_relation transitiveSet {m k} (a : Fin m) via ρ := ⟪∀ u u1, u ∈ a → u1 ∈ u → u1 ∈ a⟫

source_relation irreflexive {m k} (a : Fin m) via ρ := .all
  ((Formula.mem (Fin.last m) a.castSucc).imp (Formula.mem (Fin.last m) (Fin.last m)).neg)
  naturality_by simp only [irreflexive, Formula.rename, Formula.neg, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation membershipTransitive {m k} (a : Fin m) via ρ :=
  ⟪∀ u u1 u2, u ∈ a → u1 ∈ a → u2 ∈ a → u ∈ u1 ∧ u1 ∈ u2 → u ∈ u2⟫

source_relation comparable {m k} (a : Fin m) via ρ := ⟪∀ u u1, u ∈ a → u1 ∈ a → u = u1 ∨ u ∈ u1 ∨ u1 ∈ u⟫

source_relation linear {m k} (a : Fin m) via ρ :=
  ⟪irreflexive(a) ∧ (membershipTransitive(a) ∧ comparable(a))⟫

source_relation setMinimal {m k} (c x : Fin m) via ρ := (Formula.mem x c).conj
  (.all ((Formula.mem (Fin.last m) c.castSucc).imp (Formula.mem (Fin.last m) x.castSucc).neg))
  naturality_by simp only [setMinimal, Formula.rename, Formula.neg, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation minimalExists {m k} (c : Fin m) via ρ := ⟪∃ x, setMinimal(c, x)⟫

source_relation wellFounded {m k} (a : Fin m) via ρ :=
  ⟪∀ x, ((subset(x, a) ∧ MinimalPredicates.inhabited(x)) → minimalExists(x))⟫

source_relation ordinal {m k} (a : Fin m) via ρ := ⟪transitiveSet(a) ∧ (linear(a) ∧ wellFounded(a))⟫

theorem transitiveSet_at {m} {Γ : Context m} (a x y : Fin m) (h : Derives Γ (transitiveSet a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y x).imp (.mem y a))) := by
  have hi := Derives.allE y (Derives.allE x h)
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem irreflexive_at {m} {Γ : Context m} (a x : Fin m) (h : Derives Γ (irreflexive a)) :
    Derives Γ ((Formula.mem x a).imp (Formula.mem x x).neg) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, Formula.neg, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem chain_at {m} {Γ : Context m} (a x y z : Fin m) (h : Derives Γ (membershipTransitive a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y a).imp ((Formula.mem z a).imp
      (((Formula.mem x y).conj (.mem y z)).imp (.mem x z))))) := by
  have hi := Derives.allE z (Derives.allE y (Derives.allE x h))
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem comparable_at {m} {Γ : Context m} (a x y : Fin m) (h : Derives Γ (comparable a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y a).imp
      ((Formula.equal x y).disj ((Formula.mem x y).disj (.mem y x))))) := by
  have hi := Derives.allE y (Derives.allE x h)
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem wellFounded_at {m} {Γ : Context m} (a c : Fin m) (h : Derives Γ (wellFounded a)) :
    Derives Γ (((subset c a).conj (MinimalPredicates.inhabited c)).imp (minimalExists c)) := by
  have hi := Derives.allE c h
  simpa only [Formula.instantiate, Formula.rename, subset_rename, MinimalPredicates.inhabited_rename, minimalExists_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.OrdinalSyntax
