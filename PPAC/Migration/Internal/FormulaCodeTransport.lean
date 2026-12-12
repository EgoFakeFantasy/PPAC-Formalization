import PPAC.Migration.Internal.FormulaCodeSyntax

/-! Typed的对象等词参数传输；不以宿主定义相等或选择改写内部载体。 -/
namespace PPAC.Migration.Internal.FormulaCodeTransport
open Source SourceAlgebra SourceLogic SyntaxTypeJudgmentSyntax FormulaCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule typed_carrier for typed () [w c n b f] along c => t using he ht

object_subst_rule code_root for formulaCode () [w n b f] along n => t using he ht

object_subst_rule code_bound for formulaCode () [w n b f] along b => t using he ht

object_subst_rule code_free for formulaCode () [w n b f] along f => t using he ht
end PPAC.Migration.Internal.FormulaCodeTransport
