import PPAC.Migration.Internal.ProjectSourceCodeSyntax

/-! Typed的对象等词参数传输；不以宿主定义相等或选择改写内部载体。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeTransport
open Source SourceAlgebra SourceLogic ProjectSourceTypeJudgmentSyntax ProjectSourceCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule typed_carrier for typed () [w c n b f] along c => t using he ht
end PPAC.Migration.Internal.ProjectSourceCodeTransport
