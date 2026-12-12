import PPAC.Migration.Internal.ProjectSourceTypeStateSyntax

/-! 实际上下文对的唯一分量将分离行判据精确还原为给定上下文的完整局部类型。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeStateRows
open Source SourceAlgebra SourceLogic PairSyntax ProjectSourceLocalSyntax ProjectSourceTypeStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeStateRows.at_pair []
end PPAC.Migration.Internal.ProjectSourceTypeStateRows
