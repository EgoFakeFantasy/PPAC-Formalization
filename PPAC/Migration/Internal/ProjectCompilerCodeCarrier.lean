import PPAC.Migration.Internal.ProjectCompilerCodeTransport

/-! The compiler code relation at a fixed carrier and its equivalence with the existential carrier presentation. -/
namespace PPAC.Migration.Internal.ProjectCompilerCodeCarrier
open Source SourceAlgebra SourceLogic PowerSetSyntax ProjectCompilerJudgmentSyntax ProjectCompilerCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs FormulaCodeCarrier.unique []

use_formula_proofs FormulaCodeCarrier.exists_carrier []

use_formula_proofs FormulaCodeCarrier.typed_of_code [typed_of_code => atCarrier_of_code,
  formulaCode => compiled, typed => atCarrier, typed_rename => atCarrier_rename,
  FormulaCodeTransport.typed_carrier => ProjectCompilerCodeTransport.atCarrier_carrier]

use_formula_proofs FormulaCodeCarrier.code_iff_typed [code_iff_typed => code_iff_atCarrier,
  formulaCode => compiled, typed => atCarrier, typed_of_code => atCarrier_of_code]
end PPAC.Migration.Internal.ProjectCompilerCodeCarrier
