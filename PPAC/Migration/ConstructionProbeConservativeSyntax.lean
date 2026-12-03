import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeConservative

namespace PPAC.Migration.ConstructionProbeConservativeSyntax
ppac_model M in_universe u
open ConstructionProbeConservative
open ConstructionProbeCones (joinProperty joinProperty_freeClosed joinProperty_semantics coneLaws coneLaws_freeClosed coneLaws_semantics)
open ConstructionProbeAlphabetMapSyntax (factorConservation factorConservation_freeClosed factorConservation_semantics)
set_option maxRecDepth 8192


def intersections {m : Nat} (D N mul mulN f : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 5 2)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 4 1)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 3 0)) (.imp (joinProperty
  D.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 4 3) (joinProperty
  N.succ.succ.succ.succ.succ.succ mulN.succ.succ.succ.succ.succ.succ 2 1 0)))))))))))


certify_project_model intersections {m} (D N mul mulN f) ↔ Intersections
  using [source_encoding, source_edge, joinProperty]


def common {m : Nat} (D N mul mulN f : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ.succ 3 1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  f.succ.succ.succ.succ 2 0)) (.imp (.existsE (.conj (.mem (.bound 0) (.bound
  N.succ.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  N.succ.succ.succ.succ.succ mulN.succ.succ.succ.succ.succ 2 0)) (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides N.succ.succ.succ.succ.succ mulN.succ.succ.succ.succ.succ 1 0)))))
  (.existsE (.conj (.mem (.bound 0) (.bound D.succ.succ.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ 4 0)) (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ 3 0))))))))))))


certify_project_model common {m} (D N mul mulN f) ↔ Common
  using [source_encoding, source_edge, project_source_rule ConstructionBaseMonoid.divides]

def conservative {m : Nat} (D N mul mulN f : Fin m) : Project.Formula 1 m :=
  .conj (ProjectSyntax.encode id (Source.SetLanguage.injection f D N))
    (.conj (factorConservation N mulN f) (.conj (intersections D N mul mulN f) (common D N mul mulN f)))

certify_project_model conservative {m} (D N mul mulN f) ↔ Conservative
  using [source_encoding, project_source_rule ForcingSupportSize.injection, factorConservation, intersections,
    common]

end PPAC.Migration.ConstructionProbeConservativeSyntax
