import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedFormulaCaseTyping

/-! 给定原源/目标构造字段后的规范项关系；成员式显式保留原零符号及两端符号相等。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaKnownFieldsSyntax
open Source SourceAlgebra SourceLogic

source_relation equalOperands {m k} (w r s a b c d x y X Y : Fin m) via ρ :=
  ⟪SyntaxCodedMixedTermSyntax.substituted(w, r, s, a, b, c, d, x, X)
    ∧ SyntaxCodedMixedTermSyntax.substituted(w, r, s, a, b, c, d, y, Y)⟫

source_relation memberOperands {m k} (w r s a b c d z Z x y X Y : Fin m) via ρ :=
  ⟪SyntaxAtomSyntax.zeroScalar(w, z) ∧ z = Z ∧ equalOperands(w, r, s, a, b, c, d, x, y, X, Y)⟫

end PPAC.Migration.Internal.SyntaxMixedFormulaKnownFieldsSyntax
