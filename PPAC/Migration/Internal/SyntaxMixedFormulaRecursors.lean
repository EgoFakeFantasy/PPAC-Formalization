import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.SyntaxMixedFormulaRecursionStep

/-! 全11类具体混合替换状态算子的原递归图实际存在唯一；原幂集提供真实集合值载体。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaRecursors
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic SyntaxMixedFormulaRecursionSyntax SyntaxMixedFormulaQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs Recursors.all_unique [SyntaxRenameRecursionStep => SyntaxMixedFormulaRecursionStep]

end PPAC.Migration.Internal.SyntaxMixedFormulaRecursors
