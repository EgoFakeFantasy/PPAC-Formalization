import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeAlphabetMap

namespace PPAC.Migration.ConstructionProbeAlphabetMapSyntax
ppac_model M in_universe u
open ConstructionProbeAlphabetMap ConstructionProbePath ConstructionProbeLetters ConstructionProbeTransitions
open ConstructionProbeMappedPathSyntax ConstructionProbeLiftHomSyntax ConstructionProbeLettersMapSyntax
open ConstructionProbeAction ConstructionProbeTarget ConstructionProbeAlphabet
set_option maxRecDepth 8192

def factorConservation {m : Nat} (N mulN f : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ.succ.succ 4 1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ.succ.succ 3 0)) (.imp (.mem (.bound 2) (.bound N.succ.succ.succ.succ.succ)) (.imp
  (ProjectSyntax.encode id (ForcingDiagramOrder.product mulN.succ.succ.succ.succ.succ 1 2 0)) (.existsE
  (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 0 3))))))))))))

certify_project_model factorConservation {m} (N mulN f) ↔ FactorConservation
  using [source_encoding, source_edge, project_source_rule ForcingDiagramOrder.product]

def actionMap {m : Nat} (A AN f g : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (ForcingDiagramOrder.product A.succ.succ.succ.succ.succ.succ 5 4 3)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 5 2)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge g.succ.succ.succ.succ.succ.succ 4 1)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge g.succ.succ.succ.succ.succ.succ 3 0)) (ProjectSyntax.encode id
  (ForcingDiagramOrder.product AN.succ.succ.succ.succ.succ.succ 2 1 0))))))))))))

certify_project_model actionMap {m} (A AN f g) ↔ ActionMap
  using [source_encoding, source_edge, project_source_rule ForcingDiagramOrder.product]

def exitMap {m : Nat} (E EN f g : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  E.succ.succ.succ.succ 3 2)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge g.succ.succ.succ.succ 3
  1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ.succ 2 0))
  (ProjectSyntax.encode id (Source.SetLanguage.edge EN.succ.succ.succ.succ 1 0)))))))))

certify_project_model exitMap {m} (E EN f g) ↔ ExitMap
  using [source_encoding, source_edge]

def coneMap {m : Nat} (S SN A AN f g : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ.succ 3 1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge g.succ.succ.succ.succ 2
  0)) (.iff (inCone SN.succ.succ.succ.succ AN.succ.succ.succ.succ 1 0) (inCone S.succ.succ.succ.succ
  A.succ.succ.succ.succ 3 2))))))))

certify_project_model coneMap {m} (S SN A AN f g) ↔ ConeMap
  using [source_encoding, source_edge, object_iff, inCone]

def alphabetSimulation {m : Nat} (S SN A AN E EN f g : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection g S SN)) (.conj (actionMap A AN f g) (.conj
  (exitMap E EN f g) (coneMap S SN A AN f g))))

certify_project_model alphabetSimulation {m} (S SN A AN E EN f g) ↔ AlphabetSimulation
  using [source_encoding, project_source_rule ForcingSupportSize.injection, actionMap, exitMap, coneMap]

end PPAC.Migration.ConstructionProbeAlphabetMapSyntax
