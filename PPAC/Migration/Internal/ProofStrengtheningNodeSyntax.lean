import PPAC.Migration.Internal.ProofStrengtheningBounds

/-! 原strengthening模式的完整纯关系式局部节点：实际原头、全部四查询及原四赋值有界存在块。 -/
namespace PPAC.Migration.Internal.ProofStrengtheningNodeSyntax
open Source SourceAlgebra SourceLogic HornExprSyntax HornBinderSyntax
open YesMetaZFC.Automation

def queryMatrix {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (graph ObjectProofNode.strengtheningShape.head w env row).conj (ProofStrengtheningSyntax.bundle w env)

def boundedMatrix {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (environmentNat 4 w env).conj ((HornExprBounds.environmentBound 4 row env).conj (queryMatrix w row env))

source_relation specificationMatrix {m l} (w z row : Fin m) (env : Fin 4 → Fin m) via ρ :=
  (environmentNat 4 w env).conj ((graph ObjectProofNode.strengtheningShape.head w env row).conj
    (ProofStrengtheningSyntax.specification w z env))
  naturality_by simp only [specificationMatrix, Formula.rename, environmentNat_rename, graph_rename, ProofStrengtheningSyntax.specification_rename]

def body {m} (w row : Fin m) : Formula (m+4) := boundedMatrix (old 4 w) (old 4 row) (slot 4)
def specificationBody {m} (w z row : Fin m) : Formula (m+4) := specificationMatrix (old 4 w) (old 4 z) (old 4 row) (slot 4)
def node {m} (w row : Fin m) : Formula m := existsMany 4 (body w row)
def specification {m} (w z row : Fin m) : Formula m := existsMany 4 (specificationBody w z row)

end PPAC.Migration.Internal.ProofStrengtheningNodeSyntax
