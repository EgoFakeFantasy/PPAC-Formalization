/- Native certificate for actual indexed probes and Path.presentedHom_ext. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeIndexedGenerators

namespace PPAC.Migration.ConstructionProbeIndexedGeneratorsSyntax
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeLiftHom ConstructionProbeHomExt
open ConstructionProbeHomExtSyntax ConstructionProbeLiftHomSyntax
open ConstructionProbeIndexedGenerators
set_option maxRecDepth 8192

def probeGraph {m : Nat} (w projection e K P : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge P.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound w.succ.succ)) (probe projection.succ.succ e.succ.succ K.succ.succ 1 0))))

infer_project_contract probeGraph {m} (w projection e K P) ↔ ProbeGraph

end PPAC.Migration.ConstructionProbeIndexedGeneratorsSyntax
