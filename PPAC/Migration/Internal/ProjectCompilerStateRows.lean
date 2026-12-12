import PPAC.Migration.Internal.ProjectCompilerStateSyntax

/-! Reading the row predicate at an encoded ordered pair. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateRows
open Source SourceAlgebra SourceLogic PairSyntax ProjectCompilerLocalSyntax ProjectCompilerStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeStateRows.at_pair [localType => localStep,
  localType_rename => localStep_rename, subst_free => subst_output]
end PPAC.Migration.Internal.ProjectCompilerStateRows
