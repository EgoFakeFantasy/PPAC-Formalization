import PPAC.Migration.Internal.ProjectSourceCodeCongruence

/-! 固定真实载体下，将所有Typed查询替换为SourceCode；覆盖全部内部子码及后继见证。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeCriterionTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax SyntaxLogicalSyntax SyntaxAtomSyntax
open ProjectSourceTypeJudgmentSyntax ProjectSourceCodeSyntax ProjectSourceCodeCongruence
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs FormulaCodeCriterionTransfer.constructor_criteria [
  formulaCode => sourceCode,
  FormulaCodeCarrier => ProjectSourceCodeCarrier,
  FormulaCodeRecursiveSyntax => ProjectSourceCodeRecursiveSyntax,
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax,
  SyntaxTypeLocalTransfer => ProjectSourceTypeLocalTransfer]

use_formula_proofs FormulaCodeCriterionTransfer.binary_iff [
  FormulaCodeRecursiveSyntax => ProjectSourceCodeRecursiveSyntax,
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax,
  SyntaxTypeLocalTransfer => ProjectSourceTypeLocalTransfer]

use_formula_proofs FormulaCodeCriterionTransfer.all_iff [
  SyntaxTypeLocalTransfer => ProjectSourceTypeLocalTransfer,
  atomic => ProjectSourceAtomSyntax.atomic,
  FormulaCodeRecursiveSyntax => ProjectSourceCodeRecursiveSyntax,
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax]

theorem criterion_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b f : Fin m)
    (hc : Derives Γ (carrier w a c)) :
    Derives Γ ((ProjectSourceTypeRecursiveSyntax.criterion w c n b f).iff (ProjectSourceCodeRecursiveSyntax.criterion w n b f)) :=
  conj_congr (ProjectSourceTypeLocalTransfer.iff_refl _) (all_iff hZ w a c n b f hc)
end PPAC.Migration.Internal.ProjectSourceCodeCriterionTransfer
