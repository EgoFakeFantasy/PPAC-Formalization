import PPAC.Migration.Internal.ProjectSourceTypeEvaluationExistence

/-! 实际后继域与完整图任意改变时，原类型状态求值仍相同；全部候选输出在对象层比较。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeEvaluationUnique
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectSourceTypeEvaluationSyntax
open ProjectSourceTypeRecursionSyntax
open SyntaxAtomSyntax (two two_map)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeEvaluationUnique.typed_uniqueness [SyntaxTypeRecursionStep => ProjectSourceTypeRecursionStep]

end PPAC.Migration.Internal.ProjectSourceTypeEvaluationUnique
