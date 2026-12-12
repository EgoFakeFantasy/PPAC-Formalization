import PPAC.Migration.Internal.SyntaxMixedFormulaKnownFieldsSyntax

/-! 所有内部候选的原分支精确字段双条件；两端字段由原同码单射恢复，使用原存在和等词规则。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaRawFields
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameBinders SyntaxMixedFormulaKnownFieldsSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs RawFields.equality_iff [SyntaxRenameAtomSyntax => SyntaxMixedFormulaAtomSyntax,
    SyntaxRenameAtomicSubst => SyntaxMixedFormulaAtomicSubst,
    SyntaxRenameEndpointSubst => SyntaxMixedFormulaEndpointSubst,
    SyntaxRenameJudgmentSubst => SyntaxMixedFormulaJudgmentSubst,
    SyntaxRenameJudgmentSyntax.renamed => SyntaxMixedFormulaJudgmentSyntax.substituted,
    SyntaxRenameJudgmentSyntax.renamed_rename => SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
    SyntaxRenameLogicalSubst => SyntaxMixedFormulaLogicalSubst,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax]

end PPAC.Migration.Internal.SyntaxMixedFormulaRawFields
