/- Pure membership existence certificate for the source generator map and old gate. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeGenerator
import PPAC.Migration.ConstructionProbeOldEmbeddingSyntax

namespace PPAC.Migration.ConstructionProbeGeneratorSyntax
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeGenerator ConstructionProbeOldEmbedding ConstructionProbeWordMonoid
set_option maxRecDepth 8192

def generatorGraph {m : Nat} (w D S unit K : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge K.succ.succ 1 0)) (cons
    w.succ.succ D.succ.succ S.succ.succ 1 unit.succ.succ 0))))

certify_project_model generatorGraph {m} (w D S unit K) ↔ GeneratorGraph
  using [object_iff, source_encoding, source_edge, cons]

end PPAC.Migration.ConstructionProbeGeneratorSyntax
