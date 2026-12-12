import PPAC.Migration.Internal.ProjectSourceTypeEvaluationUnique

/-! 任意内部原序数递归图的每条边，恰为相应索引的实际后继域类型状态求值。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeGraphValues
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectSourceTypeEvaluationSyntax ProjectSourceTypeRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeGraphValues.against_data [
  SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.against_value [
  SyntaxTypeEvaluationUnique => ProjectSourceTypeEvaluationUnique, SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.value_of_edge [
  SyntaxTypeEvaluationUnique => ProjectSourceTypeEvaluationUnique, SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep, SyntaxTypeRecursors => ProjectSourceTypeRecursors]

use_formula_proofs SyntaxTypeGraphValues.edge_of_data [
  SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]

use_formula_proofs SyntaxTypeGraphValues.edge_of_value [
  SyntaxTypeEvaluationUnique => ProjectSourceTypeEvaluationUnique, SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]
end PPAC.Migration.Internal.ProjectSourceTypeGraphValues
