import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectCompilerHistory

/-! The compiler judgment at a given carrier and its behavior under renaming. -/
namespace PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxTermSyntax ProjectCompilerEvaluationSyntax

source_relation atCarrier {m k} (w c n b f : Fin m) via r :=
  ⟪n ∈ w ∧ contexts(w, b, f) ∧ (∃ x, evaluation(w, c, n, x) ∧ edge(x, b, f))⟫

theorem intro_atCarrier {m} {Γ : Context m} (w c n b f v : Fin m) (hn : Derives Γ (.mem n w))
    (hc : Derives Γ (contexts w b f)) (hv : Derives Γ (evaluation w c n v)) (he : Derives Γ (edge v b f)) :
    Derives Γ (atCarrier w c n b f) := by
  apply Derives.conjI hn
  apply Derives.conjI hc
  apply Derives.exI v
  simp only [Formula.instantiate, Formula.rename, evaluation_rename, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hv he

theorem eliminate_atCarrier {m} {Γ : Context m} (w c n b f : Fin m) (q : Formula m) (ht : Derives Γ (atCarrier w c n b f))
    (hc : Derives (Context.add
      ((evaluation w.castSucc c.castSucc n.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc))
      (Context.image Formula.raise Γ)) q.raise) : Derives Γ q := .exE (.conjR (.conjR ht)) hc
end PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax
