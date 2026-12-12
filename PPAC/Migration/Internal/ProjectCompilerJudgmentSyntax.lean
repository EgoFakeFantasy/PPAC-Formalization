import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectCompilerHistory

/-! The compiler judgment at a given carrier and its behavior under renaming. -/
namespace PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxTermSyntax ProjectCompilerEvaluationSyntax

source_relation atCarrier {m k} (w c n b f : Fin m) via r :=
  ⟪n ∈ w ∧ contexts(w, b, f) ∧ (∃ x, evaluation(w, c, n, x) ∧ edge(x, b, f))⟫

use_formula_proofs SyntaxTypeJudgmentSyntax.intro_typed [intro_typed => intro_atCarrier,
  typed => atCarrier]

theorem eliminate_atCarrier {m} {Γ : Context m} (w c n b f : Fin m) (q : Formula m) (ht : Derives Γ (atCarrier w c n b f))
    (hc : Derives (Context.add
      ((evaluation w.castSucc c.castSucc n.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc))
      (Context.image Formula.raise Γ)) q.raise) : Derives Γ q := .exE (.conjR (.conjR ht)) hc
end PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax
