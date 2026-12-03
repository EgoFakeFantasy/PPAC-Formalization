import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.OrderedPairLogic
import PPAC.Migration.ZFEquivalence

/-! 源PP/AC实际图公式的纯对象展开；functionOn同时排除杂项并保证完整定义域。 -/
namespace PPAC.Migration.GraphSyntax
open Source SourceAlgebra PairSyntax

source_relation edge {m k} (f x y : Fin m) via r := ⟪∃ x1, x1 ∈ f ∧ ordered(x1, x, y)⟫

source_relation hasEdge {m k} (f x : Fin m) via r := ⟪∃ x1, edge(f, x, x1)⟫

source_relation entryOn {m k} (d p : Fin m) via r := ⟪∃ x x1, x ∈ d ∧ ordered(p, x, x1)⟫

source_relation entriesOn {m k} (f d : Fin m) via r := ⟪∀ u, u ∈ f → entryOn(d, u)⟫

source_relation valueAt {m k} (f x y : Fin m) via r := ⟪edge(f, x, y) ∧ (∀ u, edge(f, x, u) → u = y)⟫

source_relation valueExists {m k} (f x : Fin m) via r := ⟪∃ x1, valueAt(f, x, x1)⟫

source_relation totalOn {m k} (f d : Fin m) via r := ⟪∀ u, u ∈ d → valueExists(f, u)⟫

source_relation functionOn {m k} (f d : Fin m) via r := ⟪entriesOn(f, d) ∧ totalOn(f, d)⟫

theorem edge_original {m} (f x y : Fin m) : Source.SetLanguage.edge f x y = edge f x y := rfl

theorem entries_at {m} {Γ : Context m} (f d p : Fin m) (h : Derives Γ (entriesOn f d)) :
    Derives Γ ((Formula.mem p f).imp (entryOn d p)) := by
  have hi := Derives.allE p h
  simpa only [Formula.instantiate, Formula.rename, entryOn_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem total_at {m} {Γ : Context m} (f d x : Fin m) (h : Derives Γ (totalOn f d)) :
    Derives Γ ((Formula.mem x d).imp (valueExists f x)) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, valueExists_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem unique_at {m} {Γ : Context m} (f x y z : Fin m) (h : Derives Γ (valueAt f x y)) :
    Derives Γ ((edge f x z).imp (.equal z y)) := by
  have hi := Derives.allE z (Derives.conjR h)
  simpa only [Formula.instantiate, Formula.rename, edge_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
theorem functionOn_original {m} (f d : Fin m) : Source.SetLanguage.functionOn f d = functionOn f d := by
  simp only [Source.SetLanguage.functionOn, edge_original, ordered_original]
  change (functionOn (0 : Fin 2) 1).rename (Source.SetLanguage.args2 f d) = _
  rw [functionOn_rename, args2_first, args2_second]
end PPAC.Migration.GraphSyntax
