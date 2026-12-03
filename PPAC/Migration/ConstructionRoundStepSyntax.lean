/- Pinned MonoidRounds.Round.step:93 / fromBase:103.
Pure native-ZF certificate for BOTH actual weighted successor operations,
their same actual fromBase graph and original request realizations. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionRoundStep

namespace PPAC.Migration.ConstructionRoundStepSyntax
ppac_model M in_universe u
set_option maxRecDepth 8192

def objectFields {m : Nat} (w Q R top D mul e mark H C : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (ForcingDiagramPoset.leftCancelMonoid D mul e)) (.conj (ProjectSyntax.encode
  id (ForcingDiagramPoset.conical D mul e)) (.conj (ConstructionProbeSharedIntersections.conditionalJoins D
  mul) (.conj (.mem (.bound mark) (.bound D)) (.conj (.neg (Project.Formula.extensionalEq (.bound mark)
  (.bound e))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo H D R)) (.conj
  (ConstructionCutWeights.rangeBound top H) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo C D
  R)) (.conj (ConstructionProbeGateCap.bounds top C) (.conj (ConstructionProbeIntervalsSyntax.uniformMargins
  w Q D mul H C) (.conj (ConstructionDirectedHeightCost.exactMargins w Q D mul H C) (.existsE (.conj
  (ConstructionProbeLetters.representatives D.succ D.succ (0 : Fin (m+1))) (ProjectSyntax.encode id
  (Source.SetLanguage.mapsTo mul.succ (0 : Fin (m+1)) D.succ)))))))))))))))

certify_project_model objectFields {m} (w Q R top D mul e mark H C) ↔ ConstructionRoundFields.ObjectFields hM
  using [source_encoding, project_source_rule ForcingDiagramPoset.leftCancelMonoid,
    project_source_rule ForcingDiagramPoset.conical,
    interpretation_rule (ConstructionProbeSharedIntersections.conditionalJoins_semantics hM), extensional_eq,
    closure_rule (ConstructionProbeSharedIntersections.conditionalJoins_freeClosed),
    project_source_rule ForcingSupportSize.mapsTo, ConstructionCutWeights.rangeBound,
    ConstructionProbeGateCap.bounds, ConstructionProbeIntervalsSyntax.uniformMargins,
    ConstructionDirectedHeightCost.exactMargins, ConstructionProbeLetters.representatives]


def mapFields {m : Nat} (w Q D N mul mulN e eN mark markN H C HN CN f : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionProbeConservativeSyntax.conservative D N mul mulN f) (.conj
  (ConstructionProbeLiftHomSyntax.preservesProducts mul mulN f) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge f e eN)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge f mark markN))
  (.conj (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)))) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge
  HN.succ.succ.succ (1 : Fin (m+3)) (0 : Fin (m+3)))) (ProjectSyntax.encode id (Source.SetLanguage.edge
  H.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))))))))) (.conj (.forallE (.forallE (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)))) (.iff
  (ProjectSyntax.encode id (Source.SetLanguage.edge CN.succ.succ.succ (1 : Fin (m+3)) (0 : Fin (m+3))))
  (ProjectSyntax.encode id (Source.SetLanguage.edge C.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3)))))))))
  (ConstructionDirectedHeightCost.oldSuprema w Q D N mul mulN C CN f)))))))

certify_project_model mapFields {m} (w Q D N mul mulN e eN mark markN H C HN CN f) ↔ ConstructionRoundFields.MapFields hM
  using [object_iff, source_encoding, source_edge, ConstructionProbeConservativeSyntax.conservative,
    ConstructionProbeLiftHomSyntax.preservesProducts, ConstructionDirectedHeightCost.oldSuprema]


def profiles {m : Nat} (w D N mul mulN f : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ConstructionPersistentProfiles.probeProfile
  w.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ (4 : Fin (m+5)) (3 :
  Fin (m+5)) (2 : Fin (m+5)) (1 : Fin (m+5)) (0 : Fin (m+5))) (.existsE (.existsE (.existsE (.existsE
  (.existsE (.conj (ConstructionProbeMappedPathSyntax.nodeMap (0 : Fin (m+5)).succ.succ.succ.succ.succ
  f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (4 : Fin (m+10))) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (4 : Fin
  (m+5)).succ.succ.succ.succ.succ (3 : Fin (m+10)))) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (3 : Fin
  (m+5)).succ.succ.succ.succ.succ (2 : Fin (m+10)))) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (2 : Fin
  (m+5)).succ.succ.succ.succ.succ (1 : Fin (m+10)))) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (1 : Fin
  (m+5)).succ.succ.succ.succ.succ (0 : Fin (m+10)))) (ConstructionPersistentProfiles.probeProfile
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ N.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mulN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (3 : Fin (m+10)) (2 : Fin (m+10)) (1 : Fin (m+10))
  (0 : Fin (m+10)) (4 : Fin (m+10)))))))))))))))))))

certify_project_model profiles {m} (w D N mul mulN f) ↔ ConstructionRoundFields.Profiles
  using [source_encoding, source_edge, ConstructionPersistentProfiles.probeProfile,
    ConstructionProbeMappedPathSyntax.nodeMap]


def sizeBound {m : Nat} (w D N : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (Project.Formula.isInfiniteCardinal PureKuratowskiProject.convention (.bound w.succ) (.bound
  (0 : Fin (m+1)))) (.imp (ProjectSyntax.encode id (ForcingSupportSize.small D.succ (0 : Fin (m+1))))
  (ProjectSyntax.encode id (ForcingSupportSize.small N.succ (0 : Fin (m+1)))))))

certify_project_model sizeBound {m} (w D N) ↔ ConstructionRoundFields.SizeBound hM
  using [source_encoding, closure_rule (Project.Formula.isInfiniteCardinal),
    interpretation_rule (Project.Formula.satisfies_isInfiniteCardinal_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)),
    project_source_rule ForcingSupportSize.small]


def successor {m : Nat} (w Q R top zero D mul e mark H C N mulN eN markN HN CN O : Fin m) : Project.Formula 1 m :=
  (.conj (objectFields w Q R top N mulN eN markN HN CN) (.conj (mapFields w Q D N mul mulN e eN mark markN H C
  HN CN O) (.conj (ConstructionProbeOldEmbeddingSyntax.oldGraph zero D O) (.conj
  (ConstructionPersistentProfiles.hasOldGates D N mul mulN O) (.conj (profiles w D N mul mulN O) (sizeBound
  w D N))))))

certify_project_model successor {m} (w Q R top zero D mul e mark H C N mulN eN markN HN CN O) ↔ ConstructionRoundFields.Successor hM
  using [objectFields, mapFields, ConstructionProbeOldEmbeddingSyntax.oldGraph,
    ConstructionPersistentProfiles.hasOldGates, profiles, sizeBound]


def mergerDone {m : Nat} (n D N mul mulN P O roots : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo roots n N)) (.conj (.forallE (.forallE (.forallE
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge roots.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (9 : Fin (m+10)) (5 : Fin
  (m+10)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  roots.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+10)) (4 : Fin (m+10)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge O.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (7 :
  Fin (m+10)) (3 : Fin (m+10)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  O.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+10)) (2 : Fin (m+10)))) (.imp
  (ProjectSyntax.encode id (ForcingDiagramOrder.product
  mulN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (5 : Fin (m+10)) (3 : Fin (m+10)) (1 : Fin
  (m+10)))) (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product
  mulN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (4 : Fin (m+10)) (2 : Fin (m+10)) (0 : Fin
  (m+10)))) (.iff (Project.Formula.extensionalEq (.bound (1 : Fin (m+10))) (.bound (0 : Fin (m+10))))
  (ConstructionMergerRelations.rel n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  P.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (9 : Fin (m+10)) (7 : Fin (m+10)) (8 : Fin (m+10)) (6
  : Fin (m+10)))))))))))))))))))) (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge roots.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)))) (.neg
  (ProjectSyntax.encode id (Source.SetLanguage.edge O.succ.succ.succ (0 : Fin (m+3)) (1 : Fin
  (m+3)))))))))))

certify_project_model mergerDone {m} (n D N mul mulN P O roots) ↔ ConstructionRoundSuccessors.MergerDone
  using [object_iff, source_encoding, source_edge, project_source_rule ForcingSupportSize.mapsTo,
    project_source_rule ForcingDiagramOrder.product, extensional_eq, ConstructionMergerRelations.rel]


def step {m : Nat} (w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW : Fin m) : Project.Formula 1 m :=
  (.conj (successor w Q R top zero N mulN eN markN HN CN W G unitW markW HL LC O) (.conj
  (ConstructionProbeMappedPathSyntax.nodeMap f O baseW) (.conj (mapFields w Q D W mul G e unitW mark markW H
  C HL LC baseW) (.imp (profiles w D N mul mulN f) (profiles w D W mul G baseW)))))

certify_project_model step {m} (w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW) ↔ ConstructionRoundStep.Step hM
  using [successor, ConstructionProbeMappedPathSyntax.nodeMap, mapFields, profiles]

end PPAC.Migration.ConstructionRoundStepSyntax
