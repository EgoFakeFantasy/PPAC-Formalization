import PPAC.Migration.Internal.ProofForallBounds
import PPAC.Migration.Internal.HornApplicationBounds

/-! 原forall模式的完整纯关系式局部节点：实际原头、全部四查询及原四赋值有界存在块。 -/
namespace PPAC.Migration.Internal.ProofForallNodeSyntax
open Source SourceAlgebra SourceLogic HornExprSyntax HornBinderSyntax
open YesMetaZFC.Automation

def queryMatrix {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (graph ObjectProofNode.forallShape.head w env row).conj (ProofForallSyntax.bundle w env)

def boundedMatrix {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (environmentNat 4 w env).conj ((HornExprBounds.environmentBound 4 row env).conj (queryMatrix w row env))

def specificationMatrix {m} (w z row : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (environmentNat 4 w env).conj ((graph ObjectProofNode.forallShape.head w env row).conj
    (ProofForallSyntax.specification w z env))

def body {m} (w row : Fin m) : Formula (m+4) := boundedMatrix (old 4 w) (old 4 row) (slot 4)
def node {m} (w row : Fin m) : Formula m := existsMany 4 (body w row)

end PPAC.Migration.Internal.ProofForallNodeSyntax
