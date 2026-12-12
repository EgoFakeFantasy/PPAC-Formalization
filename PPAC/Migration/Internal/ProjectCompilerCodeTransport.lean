import PPAC.Migration.Internal.ProjectCompilerCodeSyntax

/-! Transport of compiler code across equal carriers, lengths and outputs. -/
namespace PPAC.Migration.Internal.ProjectCompilerCodeTransport
open Source SourceAlgebra SourceLogic ProjectCompilerJudgmentSyntax ProjectCompilerCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule atCarrier_carrier for atCarrier () [w c n b f] along c => t using he ht

object_subst_rule code_bound for compiled () [w n b f] along b => t using he ht
end PPAC.Migration.Internal.ProjectCompilerCodeTransport
