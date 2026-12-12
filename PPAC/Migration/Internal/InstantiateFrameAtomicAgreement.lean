import PPAC.Migration.Internal.AbstractFrameAtomicAgreement
import PPAC.Migration.Internal.InstantiateFrameArguments

/-! 任意深度真实frame实际推出原子项及二元参数程序的一致性，所有见证在对象量词内取得。 -/
namespace PPAC.Migration.Internal.InstantiateFrameAtomicAgreement
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractFrameAtomicAgreement.terms [AbstractFrameTerm => InstantiateFrameTerm]

use_formula_proofs AbstractFrameAtomicAgreement.pair_at_length [
  AbstractFrameArguments => InstantiateFrameArguments]

use_formula_proofs AbstractFrameAtomicAgreement.pair_iff []

use_formula_proofs AbstractFrameAtomicAgreement.pair_agreement []

end PPAC.Migration.Internal.InstantiateFrameAtomicAgreement
