import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedFormulaRecursive
import PPAC.Migration.Internal.SyntaxMixedFormulaBinderAlign

/-! 实际∃!目标码和全内部六参数成员归纳合同；不预设实际唯一输出已经成立。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOutputSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax SyntaxMixedFormulaJudgmentSyntax SyntaxMixedImageCodeSyntax

source_relation input {m k} (w r s a b c d n : Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, n, a, b) ∧ termLists(w, a, b, c, d, r, s)⟫

use_formula_proofs OutputSyntax.existsOutput [renamed => substituted,
    renamed_rename => substituted_rename]
end PPAC.Migration.Internal.SyntaxMixedFormulaOutputSyntax
