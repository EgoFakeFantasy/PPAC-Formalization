import PPAC.Migration.Internal.SyntaxNodeInjective

/-! 实际变量索引识别/唯一解码的纯对象公式；唯一性遍历所有内部候选索引。 -/
namespace PPAC.Migration.Internal.SyntaxVariableDecodeSyntax
open Source SourceAlgebra SourceLogic SyntaxVariableSyntax

def recognized {m} (bound : Bool) (w n : Fin m) : Formula m := .ex (code bound w.castSucc (Fin.last m) n.castSucc)

theorem recognized_rename {m k} (bound : Bool) (w n : Fin m) (s : Fin m → Fin k) : (recognized bound w n).rename s = recognized bound (s w) (s n) := by
  simp only [recognized, Formula.rename, code_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.Internal.SyntaxVariableDecodeSyntax
