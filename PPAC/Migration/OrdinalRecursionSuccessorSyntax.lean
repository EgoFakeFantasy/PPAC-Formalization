import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.OrdinalRecursionExtension

/-! 实际后继递归图及保留旧前段的扩展结果；没有预设存在的字段。 -/
namespace PPAC.Migration.OrdinalRecursionSuccessorSyntax
open Source SourceAlgebra SourceLogic GraphSyntax RestrictionSyntax OrdinalSyntax OrdinalRecursionSyntax
open ReplacementPredicates (paramsUp)

source_relation extension {n m k} (p : Formula (n+3)) (ρ : Fin n → Fin m) (g s f d : Fin m) via r :=
  ⟪OmegaSyntax.successor(s, d) ∧ ordinal(s) ∧ recursor(p, ρ, g, s) ∧ restrict(f, g, d)⟫

source_relation extensionExists {n m k} (p : Formula (n+3)) (ρ : Fin n → Fin m) (f d : Fin m) via r := .ex (.ex
  (extension p (paramsUp (paramsUp ρ)) (Fin.last (m+1)) (Fin.last m).castSucc f.castSucc.castSucc d.castSucc.castSucc))
  naturality_by simp only [extensionExists, Formula.rename, extension_rename, paramsUp, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation successorGraph {n m k} (p : Formula (n+3)) (ρ : Fin n → Fin m) (d g : Fin m) via r := .ex
  ((OmegaSyntax.successor (Fin.last m) d.castSucc).conj (recursor p (paramsUp ρ) g.castSucc (Fin.last m)))
  naturality_by simp only [successorGraph, Formula.rename, OmegaSyntax.successor_rename, recursor_rename, paramsUp, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation successorExists {n m k} (p : Formula (n+3)) (ρ : Fin n → Fin m) (d : Fin m) via r := .ex
  (successorGraph p (paramsUp ρ) d.castSucc (Fin.last m))
  naturality_by simp only [successorExists, Formula.rename, successorGraph_rename, paramsUp, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_extension {n m} {Γ : Context m} (p : Formula (n+3)) (ρ : Fin n → Fin m) (g s f d : Fin m)
    (hx : Derives Γ (extension p ρ g s f d)) : Derives Γ (extensionExists p ρ f d) := by
  supply_objects [s, g] by_matrix [Formula.rename, extension_rename, paramsUp, Formula.liftRen] using hx

theorem intro_successor {n m} {Γ : Context m} (p : Formula (n+3)) (ρ : Fin n → Fin m) (d g s : Fin m)
    (hs : Derives Γ (OmegaSyntax.successor s d)) (hg : Derives Γ (recursor p ρ g s)) : Derives Γ (successorGraph p ρ d g) := by
  supply_objects [s] by_matrix [Formula.rename, OmegaSyntax.successor_rename, recursor_rename, paramsUp] using
    Derives.conjI hs hg
end PPAC.Migration.OrdinalRecursionSuccessorSyntax
