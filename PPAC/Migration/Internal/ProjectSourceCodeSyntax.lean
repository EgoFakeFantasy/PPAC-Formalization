import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectSourceTypeRecursive

/-! 消去额外载体参数的内部公式码关系；所有幂集与类型见证均为对象存在量词。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeSyntax
open Source SourceAlgebra SourceLogic PowerSetSyntax ProjectSourceTypeJudgmentSyntax

source_relation carrier {m k} (w a c : Fin m) via r := ⟪powerOf(a, w) ∧ powerOf(c, a)⟫
source_relation existsCarrier {m k} (w : Fin m) via r := ⟪∃ x x1, carrier(w, x, x1)⟫
def body {m} (w n b f : Fin m) : Formula (m+2) :=
  (carrier w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    (typed w.castSucc.castSucc (Fin.last (m+1)) n.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc)
def sourceCode {m} (w n b f : Fin m) : Formula m := .ex (.ex (body w n b f))

theorem sourceCode_rename {m k} (w n b f : Fin m) (r : Fin m → Fin k) :
    (sourceCode w n b f).rename r = sourceCode (r w) (r n) (r b) (r f) := by
  simp only [sourceCode, body, Formula.rename, carrier_rename, typed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs FormulaCodeSyntax.intro_code [formulaCode => sourceCode]

use_formula_proofs SyntaxTypeStateSyntax.eliminate_row [eliminate_row => eliminate_code, h => b,
  p => f, hr => ht, row => sourceCode, rowBody => body]
end PPAC.Migration.Internal.ProjectSourceCodeSyntax
