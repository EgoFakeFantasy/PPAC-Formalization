import PPAC.Migration.Internal.SyntaxMixedFormulaRecursive

/-! 固定MixedFormulaSubst参数的原对象等词替换；不采用宿主数据选择。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax SyntaxMixedFormulaJudgmentSyntax

use_formula_proofs JudgmentSubst.subst_r [renamed => substituted,
    renamed_rename => substituted_rename]

object_subst_rule subst_s for substituted () [w r s a b c d n q] along s => s1 using he hr

end PPAC.Migration.Internal.SyntaxMixedFormulaJudgmentSubst
