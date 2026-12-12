import PPAC.Migration.Internal.AbstractFrameTermFiber
import PPAC.Migration.Internal.InstantiateFrameTerm

/-! 任意内部深度frame给出真实原Run1有类型唯一纤维及全部输入项的Promise证明。 -/
namespace PPAC.Migration.Internal.InstantiateFrameTermFiber
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractFrameTermFiber.agreement [AbstractFrameTerm => InstantiateFrameTerm]

use_formula_proofs AbstractFrameTermFiber.fiber []

use_formula_proofs AbstractFrameTermFiber.promise []

end PPAC.Migration.Internal.InstantiateFrameTermFiber
