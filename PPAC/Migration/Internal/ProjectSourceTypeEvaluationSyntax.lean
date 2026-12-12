import PPAC.Migration.Internal.ProjectSourceTypeRecursors

/-! 类型状态求值保留实际后继域、完整原递归图和索引真边；全部见证在对象层。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeEvaluationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax
open ProjectSourceTypeRecursionSyntax

use_formula_proofs SyntaxTypeEvaluationSyntax.graph_formulas []

use_formula_proofs SyntaxTypeEvaluationSyntax.intro_value []

use_formula_proofs SyntaxTypeEvaluationSyntax.eliminate_value []

use_formula_proofs SyntaxTypeEvaluationSyntax.output_subst []
end PPAC.Migration.Internal.ProjectSourceTypeEvaluationSyntax
