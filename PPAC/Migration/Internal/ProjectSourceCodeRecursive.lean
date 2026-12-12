import PPAC.Migration.Internal.ProjectSourceCodeCriterionTransfer

/-! 无额外载体前提的完整公式码递归双条件；根/上下文候选遍历所有内部集合。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeRecursive
open Source SourceAlgebra SourceLogic OmegaSyntax PowerSetSyntax ProjectSourceCodeSyntax ProjectSourceCodeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_carrier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b f : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (carrier w a c)) :
    Derives Γ ((sourceCode w n b f).iff (criterion w n b f)) :=
  ProjectSourceTypeLocalTransfer.iff_trans (ProjectSourceCodeCarrier.code_iff_typed hZ w a c n b f hc)
    (ProjectSourceTypeLocalTransfer.iff_trans (ProjectSourceTypeRecursive.recursive_iff hZ w a c n b f hw (.conjL hc) (.conjR hc))
      (ProjectSourceCodeCriterionTransfer.criterion_iff hZ w a c n b f hc))

use_formula_proofs FormulaCodeRecursive.recursive_iff [formulaCode => sourceCode,
  formulaCode_rename => sourceCode_rename, FormulaCodeCarrier => ProjectSourceCodeCarrier]
end PPAC.Migration.Internal.ProjectSourceCodeRecursive
