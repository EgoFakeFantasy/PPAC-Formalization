import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.ProjectCompilerRecursionStep

/-! Existence and uniqueness of the compiler recursion graph on each internal ordinal. -/
namespace PPAC.Migration.Internal.ProjectCompilerRecursors
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax ProjectCompilerRecursionSyntax SyntaxContextCarrierSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeRecursors.typed_recursors [SyntaxTypeRecursionStep => ProjectCompilerRecursionStep]

end PPAC.Migration.Internal.ProjectCompilerRecursors
