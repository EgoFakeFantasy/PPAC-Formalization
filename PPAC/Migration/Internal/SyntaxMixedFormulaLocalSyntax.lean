import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedFormulaLogicalSyntax

/-! 全11构造的纯混合局部替换判据；项与binder都使用已证明的原数值环境接口。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaLocalSyntax
open Source SourceAlgebra SourceLogic SyntaxMixedFormulaQuerySyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation cases {m k} (w R S a b c d h n q : Fin m) via ρ :=
  ⟪(SyntaxMixedFormulaAtomSyntax.nullary(false, w, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaAtomSyntax.nullary(true, w, a, b, c, d, n, q))
    ∨ SyntaxMixedFormulaAtomSyntax.membership(w, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaAtomSyntax.equality(w, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.single(4, false, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.binary(0, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.binary(1, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.binary(2, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.binary(3, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.single(9, true, w, h, R, S, a, b, c, d, n, q)
    ∨ SyntaxMixedFormulaLogicalSyntax.single(10, true, w, h, R, S, a, b, c, d, n, q)⟫

source_relation content {m k} (w R S a b c d h n q : Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, n, a, b) ∧ cases(w, R, S, a, b, c, d, h, n, q)⟫

use_formula_proofs LocalSyntax.subst_R [SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax]

end PPAC.Migration.Internal.SyntaxMixedFormulaLocalSyntax
