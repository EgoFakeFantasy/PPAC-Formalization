import PPAC.Migration.Internal.SyntaxMixedFormulaCheckUnique
import PPAC.Migration.Internal.SyntaxMixedFormulaLogicalSubst

/-! 内部 Earlier 下单/双子式原混合替换分支的全候选唯一性；包含两个真实提升量词模式。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaLogicalUnique
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaOutputSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs LogicalUnique.single_data_unique [SyntaxRenameCheckUnique => SyntaxMixedFormulaCheckUnique,
    SyntaxRenameFiberUnique => SyntaxMixedFormulaFiberUnique,
    SyntaxRenameJudgmentSubst => SyntaxMixedFormulaJudgmentSubst,
    SyntaxRenameLogicalSubst => SyntaxMixedFormulaLogicalSubst,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax]

end PPAC.Migration.Internal.SyntaxMixedFormulaLogicalUnique
