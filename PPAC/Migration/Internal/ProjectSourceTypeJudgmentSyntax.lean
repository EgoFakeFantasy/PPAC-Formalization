import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectSourceTypeHistory

/-! 实际类型判断：自然码、两个自然上下文守卫和实际唯一递归状态；没有新增谓词公理。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeJudgmentSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxTermSyntax ProjectSourceTypeEvaluationSyntax

source_relation typed {m k} (w c n b f : Fin m) via r :=
  ⟪n ∈ w ∧ contexts(w, b, f) ∧ (∃ x, evaluation(w, c, n, x) ∧ edge(x, b, f))⟫

use_formula_proofs SyntaxTypeJudgmentSyntax.intro_typed []

theorem eliminate_typed {m} {Γ : Context m} (w c n b f : Fin m) (q : Formula m) (ht : Derives Γ (typed w c n b f))
    (hc : Derives (Context.add
      ((evaluation w.castSucc c.castSucc n.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc))
      (Context.image Formula.raise Γ)) q.raise) : Derives Γ q := .exE (.conjR (.conjR ht)) hc
end PPAC.Migration.Internal.ProjectSourceTypeJudgmentSyntax
