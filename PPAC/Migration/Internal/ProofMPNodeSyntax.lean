import PPAC.Migration.Internal.ProofMPBounds
import PPAC.Migration.Internal.HornApplicationBounds

/-! 原MP模式的完整纯关系式局部节点：实际原头、全部六查询及原五赋值有界存在块。 -/
namespace PPAC.Migration.Internal.ProofMPNodeSyntax
open Source SourceAlgebra SourceLogic HornExprSyntax HornBinderSyntax
open YesMetaZFC.Automation

def queryMatrix {m} (w row : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (graph ObjectProofNode.mpShape.head w env row).conj (ProofMPAllQueries.bundle w env)

def boundedMatrix {m} (w row : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (environmentNat 5 w env).conj ((HornExprBounds.environmentBound 5 row env).conj (queryMatrix w row env))

def specificationMatrix {m} (w z row : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (environmentNat 5 w env).conj ((graph ObjectProofNode.mpShape.head w env row).conj
    (ProofMPAllQueries.specification w z env))

def body {m} (w row : Fin m) : Formula (m+5) := boundedMatrix (old 5 w) (old 5 row) (slot 5)
def specificationBody {m} (w z row : Fin m) : Formula (m+5) := specificationMatrix (old 5 w) (old 5 z) (old 5 row) (slot 5)
def node {m} (w row : Fin m) : Formula m := existsMany 5 (body w row)
def specification {m} (w z row : Fin m) : Formula m := existsMany 5 (specificationBody w z row)

derive_rename specificationMatrix {m l} (w z row : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [specificationMatrix, Formula.rename, environmentNat_rename, graph_rename, ProofMPAllQueries.specification_rename]

end PPAC.Migration.Internal.ProofMPNodeSyntax
