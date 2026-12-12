import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectSourceTypeGraphValues

/-! 真实集合值求值的历史本身是完整前段递归图；当前输出是该历史的实际分离状态。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeHistory
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectSourceTypeEvaluationSyntax
open ProjectSourceTypeRecursionSyntax
open SyntaxAtomSyntax (two two_map)
open ProjectSourceTypeStateSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation stepHistory {m k} (w c n y : Fin m) via s := ⟪∃ x, graph(w, c, x, n) ∧ state(w, c, n, x, y)⟫

use_formula_proofs SyntaxTypeHistory.from_data []

use_formula_proofs SyntaxTypeHistory.from_value []
end PPAC.Migration.Internal.ProjectSourceTypeHistory
