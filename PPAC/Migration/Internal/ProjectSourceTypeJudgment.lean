import PPAC.Migration.Internal.ProjectSourceTypeJudgmentSyntax

/-! 原实际状态值的逐上下文成员恰好等于类型判断，不依赖所选后继域或递归图。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeJudgment
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxTermSyntax ProjectSourceTypeRecursionSyntax ProjectSourceTypeEvaluationSyntax ProjectSourceTypeStateSyntax ProjectSourceTypeJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeJudgment.context_of_value_edge [
  SyntaxTypeStateMembership => ProjectSourceTypeStateMembership,
  SyntaxTypeHistory => ProjectSourceTypeHistory, SyntaxFormulaLocal => ProjectSourceLocal]

use_formula_proofs SyntaxTypeJudgment.at_value [
  SyntaxTypeEvaluationUnique => ProjectSourceTypeEvaluationUnique]

use_formula_proofs SyntaxTypeJudgment.read_iff [
  SyntaxTypeGraphValues => ProjectSourceTypeGraphValues]
end PPAC.Migration.Internal.ProjectSourceTypeJudgment
