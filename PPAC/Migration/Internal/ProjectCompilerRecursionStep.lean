import PPAC.Migration.Internal.ProjectCompilerRecursionSyntax

/-! Totality and determinism of the object-language matrix for one compiler step. -/
namespace PPAC.Migration.Internal.ProjectCompilerRecursionStep
open Source SourceAlgebra SourceLogic GraphSyntax ProjectCompilerStateSyntax ProjectCompilerRecursionSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeRecursionStep.total [
  SyntaxTypeStateExistence => ProjectCompilerStateExistence]

use_formula_proofs SyntaxTypeRecursionStep.deterministic [
  SyntaxTypeStateExistence => ProjectCompilerStateExistence]
end PPAC.Migration.Internal.ProjectCompilerRecursionStep
