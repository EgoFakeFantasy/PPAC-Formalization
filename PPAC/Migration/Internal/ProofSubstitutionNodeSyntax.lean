import PPAC.Migration.Internal.ProofSubstitutionBounds
import PPAC.Migration.Internal.HornApplicationBounds

/-! 原替换模式的完整纯关系式局部节点：实际原头、全部五查询及原六赋值有界存在块。 -/
namespace PPAC.Migration.Internal.ProofSubstitutionNodeSyntax
open Source SourceAlgebra SourceLogic HornExprSyntax HornBinderSyntax
open YesMetaZFC.Automation

def queryMatrix {m} (w row : Fin m) (env : Fin 6 → Fin m) : Formula m :=
  (graph ObjectProofNode.substitutionShape.head w env row).conj (ProofSubstitutionAllQueries.bundle w env)

def boundedMatrix {m} (w row : Fin m) (env : Fin 6 → Fin m) : Formula m :=
  (environmentNat 6 w env).conj ((HornExprBounds.environmentBound 6 row env).conj (queryMatrix w row env))

def specificationMatrix {m} (w z row : Fin m) (env : Fin 6 → Fin m) : Formula m :=
  (environmentNat 6 w env).conj ((graph ObjectProofNode.substitutionShape.head w env row).conj
    (ProofSubstitutionAllQueries.specification w z env))

def body {m} (w row : Fin m) : Formula (m+6) := boundedMatrix (old 6 w) (old 6 row) (slot 6)
def specificationBody {m} (w z row : Fin m) : Formula (m+6) := specificationMatrix (old 6 w) (old 6 z) (old 6 row) (slot 6)
def node {m} (w row : Fin m) : Formula m := existsMany 6 (body w row)
def specification {m} (w z row : Fin m) : Formula m := existsMany 6 (specificationBody w z row)

derive_rename specificationMatrix {m l} (w z row : Fin m) (env : Fin 6 → Fin m) (ρ : Fin m → Fin l) by
  simp only [specificationMatrix, Formula.rename, environmentNat_rename, graph_rename, ProofSubstitutionAllQueries.specification_rename]

end PPAC.Migration.Internal.ProofSubstitutionNodeSyntax
