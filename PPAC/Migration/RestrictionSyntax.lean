import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphProperties
import PPAC.Migration.MinimalInstances

/-! 通过原完整Separation模式构造对象图限制；参数为任意内部集合。 -/
namespace PPAC.Migration.RestrictionSyntax
open Source SourceAlgebra PairSyntax GraphSyntax

source_relation subset {m k} (b d : Fin m) via r := ⟪∀ u, u ∈ b → u ∈ d⟫

source_relation restrict {m k} (g f b : Fin m) via r := ⟪∀ u, u ∈ g ↔ u ∈ f ∧ entryOn(b, u)⟫

def restrictExists {m} (f b : Fin m) : Formula m := .ex (restrict (Fin.last m) f.castSucc b.castSucc)

source_relation edgeLaw {m k} (g f b : Fin m) via r := ⟪∀ u u1, edge(g, u, u1) ↔ edge(f, u, u1) ∧ u ∈ b⟫

source_relation witness {m k} (g f b : Fin m) via r := ⟪restrict(g, f, b) ∧ functionOn(g, b) ∧ edgeLaw(g, f, b)⟫

source_relation existsRestriction {m k} (f b : Fin m) via r := ⟪∃ x, witness(x, f, b)⟫

def matrix : Formula 2 := entryOn 0 1

theorem subset_original {m} (b d : Fin m) : Source.SetLanguage.subset b d = subset b d := rfl

theorem subset_at {m} {Γ : Context m} (b d x : Fin m) (h : Derives Γ (subset b d)) :
    Derives Γ ((Formula.mem x b).imp (.mem x d)) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem restrict_at {m} {Γ : Context m} (g f b p : Fin m) (h : Derives Γ (restrict g f b)) :
    Derives Γ ((Formula.mem p g).iff ((Formula.mem p f).conj (entryOn b p))) := by
  have hi := Derives.allE p h
  simpa only [Formula.instantiate, Formula.rename, entryOn_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (p : Fin m) :
    MinimalPredicates.pred matrix ρ p = entryOn (ρ 0) p := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, entryOn_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem exists_restrict {m} {Γ : Context m} (f b : Fin m)
    (hs : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0)) :
    Derives Γ (restrictExists f b) := by
  have hi := MinimalInstances.separation_instance matrix (fun _ : Fin 1 => b) f hs
  simpa only [MinimalPredicates.separationExists, MinimalPredicates.separated, MinimalPredicates.satisfying,
    matrix_pred, restrictExists, restrict] using hi
end PPAC.Migration.RestrictionSyntax
