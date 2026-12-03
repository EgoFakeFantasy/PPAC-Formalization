/- Pinned MonoidTowers.DirectedColimit.lift/isColimit:147-168.
Pure object sentences quantify all internal cocones and actual lift graphs.
The final object Con sentence and tower/request schedule remain separate. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionDirectedLift


namespace PPAC.Migration.ConstructionDirectedLiftSyntax
ppac_model M in_universe u
open ConstructionDirectedLift
set_option maxRecDepth 8192

def fac {m : Nat} (J Domains K projection lift : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound (5 : Fin (m+6))) (.bound
  J.succ.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Domains.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (4 : Fin (m+6)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge K.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (3 : Fin (m+6)))) (.imp (.mem
  (.bound (2 : Fin (m+6))) (.bound (4 : Fin (m+6)))) (.imp (ProjectSyntax.encode id
  (ForcingDiagramOrder.product projection.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (2 : Fin (m+6)) (1 :
  Fin (m+6)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge lift.succ.succ.succ.succ.succ.succ (1
  : Fin (m+6)) (0 : Fin (m+6)))) (ProjectSyntax.encode id (Source.SetLanguage.edge (3 : Fin (m+6)) (2 : Fin
  (m+6)) (0 : Fin (m+6))))))))))))))))

certify_project_model fac {m} (J Domains K projection lift) ↔ Fac
  using [object_iff, source_encoding, source_edge, project_source_rule ForcingDiagramOrder.product]


def legs {m : Nat} (J Domains Muls Units K N GN uN : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound (4 : Fin (m+5))) (.bound
  J.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Domains.succ.succ.succ.succ.succ (4 : Fin (m+5)) (3 : Fin (m+5)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge Muls.succ.succ.succ.succ.succ (4 : Fin (m+5)) (2 : Fin (m+5)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Units.succ.succ.succ.succ.succ (4 : Fin (m+5)) (1 : Fin
  (m+5)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge K.succ.succ.succ.succ.succ (4 : Fin
  (m+5)) (0 : Fin (m+5)))) (.conj (ConstructionProbeLiftHomSyntax.preservesProducts (2 : Fin (m+5))
  GN.succ.succ.succ.succ.succ (0 : Fin (m+5))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge (0 :
  Fin (m+5)) (1 : Fin (m+5)) uN.succ.succ.succ.succ.succ)) (ConstructionProbeConservativeSyntax.conservative
  (3 : Fin (m+5)) N.succ.succ.succ.succ.succ (2 : Fin (m+5)) GN.succ.succ.succ.succ.succ (0 : Fin
  (m+5)))))))))))))))

certify_project_model legs {m} (J Domains Muls Units K N GN uN) ↔ Legs
  using [source_encoding, source_edge, ConstructionProbeLiftHomSyntax.preservesProducts,
    ConstructionProbeConservativeSyntax.conservative]


def weightedLegs {m : Nat} (J Domains Muls Heights Costs K HN CN N GN : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound (5 : Fin (m+6))) (.bound
  J.succ.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Domains.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (4 : Fin (m+6)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge Muls.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (3 : Fin (m+6)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Heights.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (2
  : Fin (m+6)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge Costs.succ.succ.succ.succ.succ.succ
  (5 : Fin (m+6)) (1 : Fin (m+6)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  K.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (0 : Fin (m+6)))) (.conj (.forallE (.forallE (.forallE
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+6)).succ.succ.succ (2 : Fin (m+9)) (1
  : Fin (m+9)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge (2 : Fin (m+6)).succ.succ.succ (2 :
  Fin (m+9)) (0 : Fin (m+9)))) (ProjectSyntax.encode id (Source.SetLanguage.edge
  HN.succ.succ.succ.succ.succ.succ.succ.succ.succ (1 : Fin (m+9)) (0 : Fin (m+9))))))))) (.conj (.forallE
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+6)).succ.succ.succ
  (2 : Fin (m+9)) (1 : Fin (m+9)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge (1 : Fin
  (m+6)).succ.succ.succ (2 : Fin (m+9)) (0 : Fin (m+9)))) (ProjectSyntax.encode id (Source.SetLanguage.edge
  CN.succ.succ.succ.succ.succ.succ.succ.succ.succ (1 : Fin (m+9)) (0 : Fin (m+9))))))))) (.forallE (.forallE
  (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin
  (m+6)).succ.succ.succ.succ.succ (4 : Fin (m+11)) (2 : Fin (m+11)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge (0 : Fin (m+6)).succ.succ.succ.succ.succ (3 : Fin (m+11)) (1 : Fin (m+11))))
  (.imp (ConstructionProbeCostSupremum.cap (4 : Fin (m+6)).succ.succ.succ.succ.succ (3 : Fin
  (m+6)).succ.succ.succ.succ.succ (1 : Fin (m+6)).succ.succ.succ.succ.succ (4 : Fin (m+11)) (3 : Fin (m+11))
  (0 : Fin (m+11))) (ConstructionProbeCostSupremum.cap
  N.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  GN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  CN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (2 : Fin (m+11)) (1 : Fin (m+11)) (0 : Fin
  (m+11)))))))))))))))))))))))))

certify_project_model weightedLegs {m} (J Domains Muls Heights Costs K HN CN N GN) ↔ WeightedLegs
  using [object_iff, source_encoding, source_edge, ConstructionProbeCostSupremum.cap]


def markLegs {m : Nat} (J Marks K mN : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.imp (.mem (.bound (2 : Fin (m+3))) (.bound J.succ.succ.succ)) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Marks.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3))))
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge K.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))))
  (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+3)) (1 : Fin (m+3))
  mN.succ.succ.succ))))))))

certify_project_model markLegs {m} (J Marks K mN) ↔ MarkLegs
  using [source_encoding, source_edge]


def liftLaws {m : Nat} (J Domains K projection L N G GN unit uN mark mN HL LC HN CN lift : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo lift L N)) (.conj
  (ConstructionDirectedWeights.graph J Domains K projection lift) (.conj (fac J Domains K projection lift)
  (.conj (ConstructionProbeLiftHomSyntax.preservesProducts G GN lift) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge lift unit uN)) (.conj (ConstructionProbeConservativeSyntax.conservative L N G GN
  lift) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge lift mark mN)) (.conj (.forallE (.forallE
  (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge lift.succ.succ.succ (2 : Fin (m+3)) (1 :
  Fin (m+3)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge HL.succ.succ.succ (2 : Fin (m+3)) (0
  : Fin (m+3)))) (ProjectSyntax.encode id (Source.SetLanguage.edge HN.succ.succ.succ (1 : Fin (m+3)) (0 :
  Fin (m+3))))))))) (.conj (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge lift.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)))) (.iff (ProjectSyntax.encode
  id (Source.SetLanguage.edge LC.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3)))) (ProjectSyntax.encode id
  (Source.SetLanguage.edge CN.succ.succ.succ (1 : Fin (m+3)) (0 : Fin (m+3))))))))) (.conj (.forallE
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  lift.succ.succ.succ.succ.succ (4 : Fin (m+5)) (2 : Fin (m+5)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge lift.succ.succ.succ.succ.succ (3 : Fin (m+5)) (1 : Fin (m+5)))) (.imp
  (ConstructionProbeCostSupremum.cap L.succ.succ.succ.succ.succ G.succ.succ.succ.succ.succ
  LC.succ.succ.succ.succ.succ (4 : Fin (m+5)) (3 : Fin (m+5)) (0 : Fin (m+5)))
  (ConstructionProbeCostSupremum.cap N.succ.succ.succ.succ.succ GN.succ.succ.succ.succ.succ
  CN.succ.succ.succ.succ.succ (2 : Fin (m+5)) (1 : Fin (m+5)) (0 : Fin (m+5))))))))))) (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo (0 : Fin (m+1)) L.succ N.succ)) (.imp (fac J.succ
  Domains.succ K.succ projection.succ (0 : Fin (m+1))) (Project.Formula.extensionalEq (.bound (0 : Fin
  (m+1))) (.bound lift.succ)))))))))))))))

certify_project_model liftLaws {m} (J Domains K projection L N G GN unit uN mark mN HL LC HN CN lift) ↔ LiftLaws
  using [object_iff, source_encoding, source_edge, project_source_rule ForcingSupportSize.mapsTo,
    ConstructionDirectedWeights.graph, fac, ConstructionProbeLiftHomSyntax.preservesProducts,
    ConstructionProbeConservativeSyntax.conservative, ConstructionProbeCostSupremum.cap, extensional_eq]


def universalProperty {m : Nat} (J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp
  (ConstructionDirectedWeightData.weightFamily J.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ (5 : Fin (m+7)) (6 : Fin (m+7))) (.imp
  (ConstructionDirectedWeightData.stable J.succ.succ.succ.succ.succ.succ.succ
  E.succ.succ.succ.succ.succ.succ.succ Domains.succ.succ.succ.succ.succ.succ.succ
  F.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7))) (.imp (legs J.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ Muls.succ.succ.succ.succ.succ.succ.succ
  Units.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (5 : Fin (m+7)) (4 : Fin (m+7)) (3 : Fin (m+7)))
  (.imp (weightedLegs J.succ.succ.succ.succ.succ.succ.succ Domains.succ.succ.succ.succ.succ.succ.succ
  Muls.succ.succ.succ.succ.succ.succ.succ Heights.succ.succ.succ.succ.succ.succ.succ
  Costs.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (1 : Fin (m+7)) (0 : Fin (m+7)) (5 : Fin (m+7))
  (4 : Fin (m+7))) (.imp (markLegs J.succ.succ.succ.succ.succ.succ.succ
  Marks.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (2 : Fin (m+7))) (.existsE (liftLaws
  J.succ.succ.succ.succ.succ.succ.succ.succ Domains.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin
  (m+7)).succ projection.succ.succ.succ.succ.succ.succ.succ.succ L.succ.succ.succ.succ.succ.succ.succ.succ
  (5 : Fin (m+7)).succ G.succ.succ.succ.succ.succ.succ.succ.succ (4 : Fin (m+7)).succ
  unit.succ.succ.succ.succ.succ.succ.succ.succ (3 : Fin (m+7)).succ
  mark.succ.succ.succ.succ.succ.succ.succ.succ (2 : Fin (m+7)).succ
  HL.succ.succ.succ.succ.succ.succ.succ.succ LC.succ.succ.succ.succ.succ.succ.succ.succ (1 : Fin (m+7)).succ
  (0 : Fin (m+7)).succ (0 : Fin (m+8))))))))))))))))

certify_project_model universalProperty {m} (J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC) ↔ Universal
  using [ConstructionDirectedWeightData.weightFamily, ConstructionDirectedWeightData.stable, legs, weightedLegs,
    markLegs, liftLaws]

end PPAC.Migration.ConstructionDirectedLiftSyntax
