import PPAC.Migration.Internal.ProjectCompilerEvaluationExistence

/-! Uniqueness of compiler evaluation across recursion graphs on the same input. -/
namespace PPAC.Migration.Internal.ProjectCompilerEvaluationUnique
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectCompilerEvaluationSyntax
open ProjectCompilerRecursionSyntax
open SyntaxAtomSyntax (two two_map)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeEvaluationUnique.typed_uniqueness [SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]

end PPAC.Migration.Internal.ProjectCompilerEvaluationUnique
