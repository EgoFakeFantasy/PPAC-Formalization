/- Pinned ConservativeExtensions.OverlapPrescription.map/valid_map_iff
consumed by MonoidRounds.MergerData.map. Pure native-ZF producer quantifies
all internal indices, starts, target elements and exact mapped graphs. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionMergerPrescriptionMap

namespace PPAC.Migration.ConstructionMergerPrescriptionMapSyntax
ppac_model M in_universe u
open ConstructionMergerPrescriptionMap
set_option maxRecDepth 8192

def graph {m : Nat} (P f PN : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound (0 : Fin (m+1))) (.bound PN.succ)) (ConstructionMergerPrescriptionMap.entry
  P.succ f.succ (0 : Fin (m+1)))))

interpret_project_formula graph {m} (P f PN) ↔ Graph
  closed_with [ConstructionMergerPrescriptionMap.entry_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, ConstructionMergerPrescriptionMap.entry_semantics hM]

end PPAC.Migration.ConstructionMergerPrescriptionMapSyntax
