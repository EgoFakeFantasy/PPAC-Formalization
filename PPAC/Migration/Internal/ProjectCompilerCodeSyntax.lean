import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectCompilerJudgment

/-! Set-coded carriers and the compiler code relation in the source language. -/
namespace PPAC.Migration.Internal.ProjectCompilerCodeSyntax
open Source SourceAlgebra SourceLogic PowerSetSyntax ProjectCompilerJudgmentSyntax

source_relation carrier {m k} (w a c : Fin m) via r := ⟪powerOf(a, w) ∧ powerOf(c, a)⟫
source_relation existsCarrier {m k} (w : Fin m) via r := ⟪∃ x x1, carrier(w, x, x1)⟫
def body {m} (w n b f : Fin m) : Formula (m+2) :=
  (carrier w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    (atCarrier w.castSucc.castSucc (Fin.last (m+1)) n.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc)
def compiled {m} (w n b f : Fin m) : Formula m := .ex (.ex (body w n b f))

theorem compiled_rename {m k} (w n b f : Fin m) (r : Fin m → Fin k) :
    (compiled w n b f).rename r = compiled (r w) (r n) (r b) (r f) := by
  simp only [compiled, body, Formula.rename, carrier_rename, atCarrier_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs FormulaCodeSyntax.intro_code [typed => atCarrier, formulaCode => compiled,
  typed_rename => atCarrier_rename]

use_formula_proofs SyntaxTypeStateSyntax.eliminate_row [eliminate_row => eliminate_code, h => b,
  p => f, hr => ht, row => compiled, rowBody => body]
end PPAC.Migration.Internal.ProjectCompilerCodeSyntax
