import PPAC.Migration.Internal.NativeAxiomCertificateData


/-! 七固定ZF及目标三句的实际部分测试；完整Separation／Collection仍须后续接入。 -/
namespace PPAC.Migration.Internal.FixedAxiomTableSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

def kinds (target : Bool) : List (Fin 10) :=
  if target then [0,1,2,3,4,5,6,7,8,9] else [0,1,2,3,4,5,6]

end PPAC.Migration.Internal.FixedAxiomTableSyntax
