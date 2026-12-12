import PPAC.Migration.Internal.FormulaTagDisjunction
import PPAC.Migration.Internal.SyntaxRenameEndpointSubst

/-! 每个原固定标签分支向完整 Cases 的原析取引入。 -/
namespace PPAC.Migration.Internal.SyntaxRenameBranchIntro
open Source SourceAlgebra SourceLogic

theorem intro_cases {m} {Γ : Context m} (kind : Fin 11) (w R S r s a b c d n q : Fin m)
    (hb : Derives Γ (SyntaxRenameTagCases.tagBranch kind w R S r s a b c d n q)) : Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q) :=
  FormulaTagDisjunction.introduce (fun i => SyntaxRenameTagCases.tagBranch i w R S r s a b c d n q) kind hb

end PPAC.Migration.Internal.SyntaxRenameBranchIntro
