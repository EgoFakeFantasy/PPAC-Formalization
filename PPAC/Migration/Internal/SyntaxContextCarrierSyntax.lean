import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxLogicalFields
import PPAC.Migration.PowerSetLogic

/-! 全内部上下文对和上下文状态集合的实际三层幂集载体。 -/
namespace PPAC.Migration.Internal.SyntaxContextCarrierSyntax
open Source SourceAlgebra SourceLogic PowerSetSyntax PairSyntax
source_relation pairExistsIn {m k} (c b f : Fin m) via r := ⟪∃ x, x ∈ c ∧ ordered(x, b, f)⟫

end PPAC.Migration.Internal.SyntaxContextCarrierSyntax
