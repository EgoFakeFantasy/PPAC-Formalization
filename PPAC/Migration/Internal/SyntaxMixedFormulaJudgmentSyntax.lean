import PPAC.Migration.Internal.SyntaxMixedFormulaHistory

/-! 有限纯成员公式MixedFormulaSubst；内部自然码守卫、实际集合值求值与实际七字段状态成员。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentSyntax
open Source SourceAlgebra SourceLogic SyntaxMixedFormulaQuerySyntax SyntaxMixedFormulaEvaluationSyntax

def body {m} (w r s a b c d n q : Fin m) : Formula (m+1) :=
  (evaluation w.castSucc n.castSucc (Fin.last m)).conj
    (contains w.castSucc (Fin.last m) r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc)

def substituted {m} (w r s a b c d n q : Fin m) : Formula m := (Formula.mem n w).conj (.ex (body w r s a b c d n q))

derive_rename substituted {m k} (w r s a b c d n q) with ρ using
  [body, Formula.rename, evaluation_rename, contains_rename, Formula.liftRen, Fin.lastCases_last,
   Fin.lastCases_castSucc]

use_formula_proofs JudgmentSyntax.intro_renamed [eliminate_renamed => eliminate_substituted,
    intro_renamed => intro_substituted,
    renamed => substituted]
end PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentSyntax
