import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectCompilerGraphValues

/-! The restriction of the recursion graph below a given index supplies the history of its compiler step. -/
namespace PPAC.Migration.Internal.ProjectCompilerHistory
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectCompilerEvaluationSyntax
open ProjectCompilerRecursionSyntax
open SyntaxAtomSyntax (two two_map)
open ProjectCompilerStateSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation stepHistory {m k} (w c n y : Fin m) via s := ⟪∃ x, graph(w, c, x, n) ∧ state(w, c, n, x, y)⟫

use_formula_proofs SyntaxTypeHistory.from_data []

use_formula_proofs SyntaxTypeHistory.from_value []
end PPAC.Migration.Internal.ProjectCompilerHistory
