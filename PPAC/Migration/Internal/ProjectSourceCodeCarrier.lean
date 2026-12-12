import PPAC.Migration.Internal.ProjectSourceCodeTransport

/-! 实际二层幂集载体存在唯一；SourceCode与任意真实载体上的Typed精确等价。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeCarrier
open Source SourceAlgebra SourceLogic PowerSetSyntax ProjectSourceTypeJudgmentSyntax ProjectSourceCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs FormulaCodeCarrier.unique []

use_formula_proofs FormulaCodeCarrier.exists_carrier []

use_formula_proofs FormulaCodeCarrier.typed_of_code [formulaCode => sourceCode,
  FormulaCodeTransport => ProjectSourceCodeTransport]

use_formula_proofs FormulaCodeCarrier.code_iff_typed [formulaCode => sourceCode]
end PPAC.Migration.Internal.ProjectSourceCodeCarrier
