/- Pinned MonoidRounds.Request.defaultProbe / CompleteRounds.Index/
schedule/place. Full internal Request carrier and ACTUAL exhaustive schedule/
placement graphs, arbitrary K. Ordering/ordinalization and cardinal bounds
are explicitly NOT asserted by this data-construction endpoint. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionCompleteSchedule

namespace PPAC.Migration.ConstructionCompleteScheduleSyntax
ppac_model M in_universe u
open ConstructionCompleteSchedule
set_option maxRecDepth 8192

def data {m : Nat} (Requests K A I top base Schedule Place : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionProbeLetters.representatives Requests K A) (.conj (ProjectSyntax.encode id
  (ForcingWithTopCarrier.carrier A I)) (.conj (ProjectSyntax.encode id (ForcingWithTopCarrier.empty top))
  (.conj (.mem (.bound top) (.bound I)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo Schedule
  I Requests)) (.conj (ConstructionCompleteSchedule.graph I A base Schedule) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.injection Place A I)) (.conj (ConstructionCompleteSchedule.places A Place) (.conj
  (ProjectSyntax.encode id (Source.SetLanguage.edge Schedule top base)) (.conj (.forallE (.forallE (.imp
  (.mem (.bound (1 : Fin (m+2))) (.bound Requests.succ.succ)) (.imp (.mem (.bound (0 : Fin (m+2))) (.bound
  K.succ.succ)) (.existsE (.conj (.mem (.bound (0 : Fin (m+3))) (.bound I.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (ForcingDiagramOrder.product Place.succ.succ.succ (1 : Fin (m+2)).succ (0 : Fin
  (m+2)).succ (0 : Fin (m+3)))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge
  Schedule.succ.succ.succ (0 : Fin (m+3)) (1 : Fin (m+2)).succ)) (.neg (Project.Formula.extensionalEq
  (.bound (0 : Fin (m+3))) (.bound top.succ.succ.succ))))))))))) (.conj (.forallE (.imp (.mem (.bound (0 :
  Fin (m+1))) (.bound Requests.succ)) (.existsE (.conj (.mem (.bound (0 : Fin (m+2))) (.bound I.succ.succ))
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge Schedule.succ.succ (0 : Fin (m+2)) (0 : Fin
  (m+1)).succ)) (.neg (Project.Formula.extensionalEq (.bound (0 : Fin (m+2))) (.bound top.succ.succ))))))))
  (.conj (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product
  Place.succ.succ.succ.succ (3 : Fin (m+4)) (2 : Fin (m+4)) (0 : Fin (m+4)))) (.imp (ProjectSyntax.encode id
  (ForcingDiagramOrder.product Place.succ.succ.succ.succ (3 : Fin (m+4)) (1 : Fin (m+4)) (0 : Fin (m+4))))
  (Project.Formula.extensionalEq (.bound (2 : Fin (m+4))) (.bound (1 : Fin (m+4)))))))))) (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo (0 : Fin (m+1)) I.succ Requests.succ)) (.imp
  (ConstructionCompleteSchedule.graph I.succ A.succ base.succ (0 : Fin (m+1)))
  (Project.Formula.extensionalEq (.bound (0 : Fin (m+1))) (.bound Schedule.succ)))))))))))))))))

interpret_project_formula data {m} (Requests K A I top base Schedule Place) ↔ Data
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeLetters.representatives_freeClosed,
    ConstructionCompleteSchedule.graph_freeClosed, ConstructionCompleteSchedule.places_freeClosed,
    Project.Formula.extensionalEq]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionProbeLetters.representatives_semantics hM, ForcingWithTopCarrier.carrier_semantics (M := M),
    ForcingWithTopCarrier.empty_semantics (M := M), ForcingSupportSize.mapsTo_semantics (M := M),
    ConstructionCompleteSchedule.graph_semantics hM, ForcingSupportSize.injection_semantics (M := M),
    ConstructionCompleteSchedule.places_semantics hM, ForcingDiagramOrder.product_semantics (M := M),
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)]

end PPAC.Migration.ConstructionCompleteScheduleSyntax
