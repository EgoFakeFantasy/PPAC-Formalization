import PPAC.Migration.Internal.ProjectCompilerEvaluationUnique

/-! Comparison of edges of a compiler recursion graph with values of the evaluation relation. -/
namespace PPAC.Migration.Internal.ProjectCompilerGraphValues
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectCompilerEvaluationSyntax ProjectCompilerRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeGraphValues.against_data [
  SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.against_value [
  SyntaxTypeEvaluationUnique => ProjectCompilerEvaluationUnique, SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.value_of_edge [
  SyntaxTypeEvaluationUnique => ProjectCompilerEvaluationUnique, SyntaxTypeRecursionStep => ProjectCompilerRecursionStep, SyntaxTypeRecursors => ProjectCompilerRecursors]

use_formula_proofs SyntaxTypeGraphValues.edge_of_data [
  SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.edge_of_value [
  SyntaxTypeEvaluationUnique => ProjectCompilerEvaluationUnique, SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]
end PPAC.Migration.Internal.ProjectCompilerGraphValues
