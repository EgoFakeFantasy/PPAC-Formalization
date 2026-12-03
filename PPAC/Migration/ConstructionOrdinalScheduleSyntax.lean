/- Full object sentence for the ACTUAL canonical ordinal schedule.
All previous exhaustive schedule/order fields retained; native ordinal
collapse/inverse/composition construct actual transported graphs and places. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionOrdinalSchedule

namespace PPAC.Migration.ConstructionOrdinalScheduleSyntax
ppac_model M in_universe u
open ConstructionOrdinalSchedule
set_option maxRecDepth 8192

def data {m : Nat} (Requests K A I top base Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionScheduleOrderSyntax.orderedData Requests K A I top base Schedule Place r R ordinal)
  (.conj (Project.Formula.isWellOrderCollapseFunction PureKuratowskiProject.convention (.bound collapse)
  (.bound R) (.bound I) (.bound I)) (.conj (Project.Formula.isBijectionFromTo
  PureKuratowskiProject.convention (.bound collapse) (.bound I) (.bound ordinal)) (.conj
  (Project.Formula.isBijectionFromTo PureKuratowskiProject.convention (.bound inverse) (.bound ordinal)
  (.bound I)) (.conj (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge
  inverse.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)))) (ProjectSyntax.encode id (Source.SetLanguage.edge
  collapse.succ.succ (0 : Fin (m+2)) (1 : Fin (m+2))))))) (.conj (.forallE (.forallE (.forallE (.forallE
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge collapse.succ.succ.succ.succ (3 : Fin (m+4)) (1 :
  Fin (m+4)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge collapse.succ.succ.succ.succ (2 : Fin
  (m+4)) (0 : Fin (m+4)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge R.succ.succ.succ.succ (3
  : Fin (m+4)) (2 : Fin (m+4)))) (.mem (.bound (1 : Fin (m+4))) (.bound (0 : Fin (m+4))))))))))) (.conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo ordSchedule ordinal Requests)) (.conj
  (ConstructionProbeMappedPathSyntax.nodeMap inverse Schedule ordSchedule) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.injection ordPlace A ordinal)) (.conj (ConstructionProbeMappedPathSyntax.nodeMap Place
  collapse ordPlace) (.conj (.mem (.bound last) (.bound ordinal)) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge collapse top last)) (.conj (Project.Formula.isOrdinal (.bound last)) (.conj
  (.forallE (.iff (.mem (.bound (0 : Fin (m+1))) (.bound ordinal.succ)) (.disj (.mem (.bound (0 : Fin
  (m+1))) (.bound last.succ)) (Project.Formula.extensionalEq (.bound (0 : Fin (m+1))) (.bound last.succ)))))
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge ordSchedule last base)) (.conj (.forallE
  (.forallE (.imp (.mem (.bound (1 : Fin (m+2))) (.bound Requests.succ.succ)) (.imp (.mem (.bound (0 : Fin
  (m+2))) (.bound K.succ.succ)) (.existsE (.conj (.mem (.bound (0 : Fin (m+3))) (.bound
  last.succ.succ.succ)) (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product ordPlace.succ.succ.succ
  (2 : Fin (m+3)) (1 : Fin (m+3)) (0 : Fin (m+3)))) (ProjectSyntax.encode id (Source.SetLanguage.edge
  ordSchedule.succ.succ.succ (0 : Fin (m+3)) (2 : Fin (m+3))))))))))) (.conj (.forallE (.forallE (.forallE
  (.forallE (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product ordPlace.succ.succ.succ.succ (3 :
  Fin (m+4)) (2 : Fin (m+4)) (0 : Fin (m+4)))) (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product
  ordPlace.succ.succ.succ.succ (3 : Fin (m+4)) (1 : Fin (m+4)) (0 : Fin (m+4))))
  (Project.Formula.extensionalEq (.bound (2 : Fin (m+4))) (.bound (1 : Fin (m+4)))))))))) (.conj (.forallE
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge collapse.succ.succ.succ (2 :
  Fin (m+3)) (1 : Fin (m+3)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge
  ordSchedule.succ.succ.succ (1 : Fin (m+3)) (0 : Fin (m+3)))) (ProjectSyntax.encode id
  (Source.SetLanguage.edge Schedule.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))))))))) (.forallE
  (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product
  Place.succ.succ.succ.succ (3 : Fin (m+4)) (2 : Fin (m+4)) (1 : Fin (m+4)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge collapse.succ.succ.succ.succ (1 : Fin (m+4)) (0 : Fin (m+4))))
  (ProjectSyntax.encode id (ForcingDiagramOrder.product ordPlace.succ.succ.succ.succ (3 : Fin (m+4)) (2 :
  Fin (m+4)) (0 : Fin (m+4))))))))))))))))))))))))))))

interpret_project_formula data {m} (Requests K A I top base Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last) ↔ Data hM
  closed_with [ProjectSyntax.freeClosed, ConstructionScheduleOrderSyntax.orderedData_freeClosed,
    ConstructionProbeMappedPathSyntax.nodeMap_freeClosed, Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionScheduleOrderSyntax.orderedData_semantics hM,
    Project.Formula.satisfies_isWellOrderCollapseFunction_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isBijectionFromTo_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    ForcingSupportSize.mapsTo_semantics (M := M), ForcingSupportSize.injection_semantics (M := M),
    ConstructionProbeMappedPathSyntax.nodeMap_semantics hM, Project.Formula.satisfies_isOrdinal_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    ForcingDiagramOrder.product_semantics (M := M)]

end PPAC.Migration.ConstructionOrdinalScheduleSyntax
