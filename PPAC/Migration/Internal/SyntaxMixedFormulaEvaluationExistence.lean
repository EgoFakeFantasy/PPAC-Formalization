import PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationSyntax

/-! 原ZF实际构造后继域、完整混合替换集合值递归图及真边，覆盖每个内部原序数索引。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationExistence
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxMixedFormulaEvaluationSyntax
open SyntaxMixedFormulaRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
    (hn : Derives Γ (ordinal n)) : Derives Γ (existsValue w n) :=
  OrdinalEvaluation.exists_value matrix (one w) hZ n hn (SyntaxMixedFormulaRecursors.all_unique hZ w)

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (existsValue w n) :=
  exists_value hZ w n (NaturalOrderBasic.ordinal hZ w n hw hn)
end PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationExistence
