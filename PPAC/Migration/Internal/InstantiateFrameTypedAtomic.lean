import PPAC.Migration.Internal.AbstractFrameTypedAtomic
import PPAC.Migration.Internal.InstantiateFrameAtomicExisting

/-! mode2成员／等词原子输入字段全部由对象EX消去，不留下预给标量或两项见证。 -/
namespace PPAC.Migration.Internal.InstantiateFrameTypedAtomic
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractFrameTypedAtomic.membership_iff [
  AbstractFrameAtomicExisting => InstantiateFrameAtomicExisting]

use_formula_proofs AbstractFrameTypedAtomic.equality_iff [
  AbstractFrameAtomicExisting => InstantiateFrameAtomicExisting]

end PPAC.Migration.Internal.InstantiateFrameTypedAtomic
