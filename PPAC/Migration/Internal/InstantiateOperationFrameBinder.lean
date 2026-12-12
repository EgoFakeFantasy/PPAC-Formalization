import PPAC.Migration.Internal.AbstractOperationFrameBinder
import PPAC.Migration.Internal.InstantiateFrameLiftCompatibility

/-! 原mode2兼容frame对实际完整binder提升封闭；原两层各四个对象EX全部消去。 -/
namespace PPAC.Migration.Internal.InstantiateOperationFrameBinder
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractOperationFrameBinder.lifted [
  AbstractFrameLiftCompatibility => InstantiateFrameLiftCompatibility]

end PPAC.Migration.Internal.InstantiateOperationFrameBinder
