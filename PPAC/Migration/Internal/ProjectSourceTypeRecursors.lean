import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.ProjectSourceTypeRecursionStep

/-! 具体上下文集合值算子的原递归图实际存在唯一，连同实际三层载体；不依赖宿主递归。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeRecursors
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax ProjectSourceTypeRecursionSyntax SyntaxContextCarrierSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeRecursors.typed_recursors [SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]

end PPAC.Migration.Internal.ProjectSourceTypeRecursors
