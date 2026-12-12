import PPAC.Migration.Internal.FormulaTagDisjunction
import PPAC.Migration.Internal.SyntaxMixedFormulaEndpointSubst

/-! 每个原固定标签分支向完整 Cases 的原析取引入。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaBranchIntro
open Source SourceAlgebra SourceLogic

theorem intro_cases {m} {Γ : Context m} (kind : Fin 11) (w R S a b c d n q : Fin m)
    (hb : Derives Γ (SyntaxMixedFormulaTagCases.tagBranch kind w R S a b c d n q)) : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w R S a b c d n q) :=
  FormulaTagDisjunction.introduce (fun i => SyntaxMixedFormulaTagCases.tagBranch i w R S a b c d n q) kind hb

end PPAC.Migration.Internal.SyntaxMixedFormulaBranchIntro
