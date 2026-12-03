import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxNodeInjective

/-! 实际变量索引识别/唯一解码的纯对象公式；唯一性遍历所有内部候选索引。 -/
namespace PPAC.Migration.Internal.SyntaxVariableDecodeSyntax
open Source SourceAlgebra SourceLogic SyntaxVariableSyntax

source_relation recognized {m k} (bound : Bool) (w n : Fin m) via s := ⟪∃ x, code(bound, w, x, n)⟫

end PPAC.Migration.Internal.SyntaxVariableDecodeSyntax
