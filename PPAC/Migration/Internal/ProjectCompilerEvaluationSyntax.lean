import PPAC.Migration.Internal.ProjectCompilerRecursors

/-! Evaluation by an edge of a recursion graph on the successor of the input ordinal. -/
namespace PPAC.Migration.Internal.ProjectCompilerEvaluationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax
open ProjectCompilerRecursionSyntax

use_formula_proofs SyntaxTypeEvaluationSyntax.graph_formulas []

use_formula_proofs SyntaxTypeEvaluationSyntax.intro_value []

use_formula_proofs SyntaxTypeEvaluationSyntax.eliminate_value []

use_formula_proofs SyntaxTypeEvaluationSyntax.output_subst []
end PPAC.Migration.Internal.ProjectCompilerEvaluationSyntax
