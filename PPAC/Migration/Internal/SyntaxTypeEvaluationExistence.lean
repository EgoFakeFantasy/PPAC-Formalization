import PPAC.Migration.Internal.SyntaxTypeEvaluationSyntax

/-! 原ZF实际构造后继域、完整上下文集合值递归图及真边，覆盖每个内部原序数索引。 -/
namespace PPAC.Migration.Internal.SyntaxTypeEvaluationExistence
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxTypeEvaluationSyntax
open SyntaxTypeRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs SyntaxTypeEvaluationExistence.exists_value {
theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n : Fin m)
    (hn : Derives Γ (ordinal n)) : Derives Γ (existsValue w c n) := by
  have up {l} (x y : Fin l) : ReplacementPredicates.paramsUp (SyntaxAtomSyntax.two x y) =
      SyntaxAtomSyntax.two x.castSucc y.castSucc := SyntaxAtomSyntax.two_map x y Fin.castSucc
  simpa only [OrdinalEvaluation.existsValue, OrdinalEvaluation.evaluation, OrdinalEvaluation.data,
    existsValue, evaluation, data, graph, up] using
    OrdinalEvaluation.exists_value matrix (SyntaxAtomSyntax.two w c) hZ n hn (SyntaxTypeRecursors.all_unique hZ w c)
}

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (existsValue w c n) :=
  exists_value hZ w c n (NaturalOrderBasic.ordinal hZ w n hw hn)
end PPAC.Migration.Internal.SyntaxTypeEvaluationExistence
