import PPAC.Migration.Internal.ProjectSourceTypeRecursionSyntax

/-! 原Separation和Extensionality实际消去集合值算子的总单值前提，所有内部输入均覆盖。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeRecursionStep
open Source SourceAlgebra SourceLogic GraphSyntax ProjectSourceTypeStateSyntax ProjectSourceTypeRecursionSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeRecursionStep.total [
  SyntaxTypeStateExistence => ProjectSourceTypeStateExistence]

use_formula_proofs SyntaxTypeRecursionStep.deterministic [
  SyntaxTypeStateExistence => ProjectSourceTypeStateExistence]
end PPAC.Migration.Internal.ProjectSourceTypeRecursionStep
