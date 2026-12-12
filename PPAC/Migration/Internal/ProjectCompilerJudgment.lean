import PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax

/-! The compiler judgment read from an edge of the evaluated graph. -/
namespace PPAC.Migration.Internal.ProjectCompilerJudgment
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxTermSyntax ProjectCompilerRecursionSyntax ProjectCompilerEvaluationSyntax ProjectCompilerStateSyntax ProjectCompilerJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeJudgment.context_of_value_edge [
  SyntaxTypeStateMembership => ProjectCompilerStateMembership,
  SyntaxTypeHistory => ProjectCompilerHistory, SyntaxFormulaLocal => ProjectCompilerLocal]

use_formula_proofs SyntaxTypeJudgment.at_value [typed => atCarrier,
  eliminate_typed => eliminate_atCarrier, intro_typed => intro_atCarrier,
  SyntaxTypeEvaluationUnique => ProjectCompilerEvaluationUnique]

use_formula_proofs SyntaxTypeJudgment.read_iff [typed => atCarrier,
  typed_rename => atCarrier_rename, intro_typed => intro_atCarrier,
  eliminate_typed => eliminate_atCarrier, SyntaxTypeGraphValues => ProjectCompilerGraphValues]
end PPAC.Migration.Internal.ProjectCompilerJudgment
