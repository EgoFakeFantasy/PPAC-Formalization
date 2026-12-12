import PPAC.Migration.Internal.AbstractFrameAtomicExisting
import PPAC.Migration.Internal.InstantiateFrameAtomicAgreement

/-! mode2在任意内部深度frame的实际原子输入处，原完整Run3接既有四原子操作。 -/
namespace PPAC.Migration.Internal.InstantiateFrameAtomicExisting
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax

use_formula_proofs AbstractFrameAtomicExisting.modeProgram [
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  AbstractFrameAtomicAgreement => InstantiateFrameAtomicAgreement]

end PPAC.Migration.Internal.InstantiateFrameAtomicExisting
