/- Actual chosen INTERNAL wellorder/WithTop order/ordinal type of the pinned
CompleteRound exhaustive schedule. Explicit source Choice is an antecedent
inside nativeZF; it is NOT added to the final background theory. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionScheduleOrder

namespace PPAC.Migration.ConstructionScheduleOrderSyntax
ppac_model M in_universe u
open ConstructionScheduleOrder
set_option maxRecDepth 8192

def orderedData {m : Nat} (Requests K A I top base Schedule Place r R ordinal : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionCompleteScheduleSyntax.data Requests K A I top base Schedule Place) (.conj
  (Project.Formula.isSetCodedWellOrder PureKuratowskiProject.convention (.bound r) (.bound A)) (.conj
  (Project.Formula.isSetCodedWellOrder PureKuratowskiProject.convention (.bound R) (.bound I)) (.conj
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge R.succ.succ (1 : Fin (m+2)) (0
  : Fin (m+2)))) (.conj (.mem (.bound (1 : Fin (m+2))) (.bound I.succ.succ)) (.conj (.mem (.bound (0 : Fin
  (m+2))) (.bound I.succ.succ)) (ConstructionScheduleOrder.lt r.succ.succ (1 : Fin (m+2)) (0 : Fin
  (m+2)))))))) (.conj (.forallE (.imp (.mem (.bound (0 : Fin (m+1))) (.bound I.succ)) (.imp (.neg
  (Project.Formula.extensionalEq (.bound (0 : Fin (m+1))) (.bound top.succ))) (ProjectSyntax.encode id
  (Source.SetLanguage.edge R.succ (0 : Fin (m+1)) top.succ))))) (.conj (.forallE (.neg (ProjectSyntax.encode
  id (Source.SetLanguage.edge R.succ top.succ (0 : Fin (m+1)))))) (.conj (.forallE (.forallE (.imp (.mem
  (.bound (1 : Fin (m+2))) (.bound Requests.succ.succ)) (.imp (.mem (.bound (0 : Fin (m+2))) (.bound
  K.succ.succ)) (.existsE (.conj (.mem (.bound (0 : Fin (m+3))) (.bound I.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (ForcingDiagramOrder.product Place.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3))
  (0 : Fin (m+3)))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge Schedule.succ.succ.succ (0 :
  Fin (m+3)) (2 : Fin (m+3)))) (ProjectSyntax.encode id (Source.SetLanguage.edge R.succ.succ.succ (0 : Fin
  (m+3)) top.succ.succ.succ)))))))))) (.conj (Project.Formula.isWellOrderType
  PureKuratowskiProject.convention (.bound R) (.bound I) (.bound ordinal)) (.conj (Project.Formula.isOrdinal
  (.bound ordinal)) (Project.Formula.equinumerous PureKuratowskiProject.convention (.bound I) (.bound
  ordinal)))))))))))

interpret_project_formula orderedData {m} (Requests K A I top base Schedule Place r R ordinal) ↔ OrderedData hM
  closed_with [ProjectSyntax.freeClosed, ConstructionCompleteScheduleSyntax.data_freeClosed,
    ConstructionScheduleOrder.lt_freeClosed, Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionCompleteScheduleSyntax.data_semantics hM, ConstructionScheduleOrder.lt_semantics hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isSetCodedWellOrder_iff (KuratowskiZF.interpretation hM),
    Project.Formula.satisfies_isWellOrderType_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isOrdinal_iff,
    Project.Formula.satisfies_equinumerous_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    ForcingDiagramOrder.product_semantics (M := M)]

end PPAC.Migration.ConstructionScheduleOrderSyntax
