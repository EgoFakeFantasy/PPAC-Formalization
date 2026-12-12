import PPAC.Migration.Internal.ProjectSourceLocalSyntax

/-! 完整Project十二构造局部判据保留全部内部上下文守卫和真实自然码范围。 -/
namespace PPAC.Migration.Internal.ProjectSourceLocal
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax ProjectSourceLocalSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxFormulaLocal.context [SyntaxAtomCases => ProjectSourceAtoms]
end PPAC.Migration.Internal.ProjectSourceLocal
