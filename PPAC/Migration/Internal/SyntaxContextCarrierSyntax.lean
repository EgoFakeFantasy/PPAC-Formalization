import PPAC.Migration.Internal.SyntaxLogicalFields
import PPAC.Migration.PowerSetLogic

/-! 全内部上下文对和上下文状态集合的实际三层幂集载体。 -/
namespace PPAC.Migration.Internal.SyntaxContextCarrierSyntax
open Source SourceAlgebra SourceLogic PowerSetSyntax PairSyntax
def pairExistsIn {m} (c b f : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) c.castSucc).conj (ordered (Fin.last m) b.castSucc f.castSucc))

derive_rename pairExistsIn {m k} (c b f) with r using
  [Formula.rename, ordered_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.Internal.SyntaxContextCarrierSyntax
