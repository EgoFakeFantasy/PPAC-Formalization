import PPAC.Migration.Internal.ProjectCompilerEvaluationSyntax

/-! Existence of the compiler value at every internal ordinal, specialized to internal naturals. -/
namespace PPAC.Migration.Internal.ProjectCompilerEvaluationExistence
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectCompilerEvaluationSyntax
open ProjectCompilerRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeEvaluationExistence.exists_value [
  SyntaxTypeRecursors => ProjectCompilerRecursors]

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (existsValue w c n) :=
  exists_value hZ w c n (NaturalOrderBasic.ordinal hZ w n hw hn)
end PPAC.Migration.Internal.ProjectCompilerEvaluationExistence
