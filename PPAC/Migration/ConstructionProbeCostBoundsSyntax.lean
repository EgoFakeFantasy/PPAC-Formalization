/- Pure-set certificate for the pinned probe inside/outside cost estimates. -/
import PPAC.Migration.ConstructionProbeCostBounds

namespace PPAC.Migration.ConstructionProbeCostBoundsSyntax
ppac_model M in_universe u
open ConstructionProbeCostBounds ConstructionRealCuts ConstructionCutAddition
open ConstructionProbeAlphabet (inCone inCone_freeClosed inCone_semantics)
set_option maxRecDepth 8192

end PPAC.Migration.ConstructionProbeCostBoundsSyntax
