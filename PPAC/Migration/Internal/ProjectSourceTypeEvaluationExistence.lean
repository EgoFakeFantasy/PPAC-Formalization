import PPAC.Migration.Internal.ProjectSourceTypeEvaluationSyntax

/-! 原ZF实际构造后继域、完整上下文集合值递归图及真边，覆盖每个内部原序数索引。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeEvaluationExistence
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectSourceTypeEvaluationSyntax
open ProjectSourceTypeRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeEvaluationExistence.exists_value [
  SyntaxTypeRecursors => ProjectSourceTypeRecursors]

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (existsValue w c n) :=
  exists_value hZ w c n (NaturalOrderBasic.ordinal hZ w n hw hn)
end PPAC.Migration.Internal.ProjectSourceTypeEvaluationExistence
