import PPAC.Migration.ModelFormulaContract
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


interpret_project_formula intersections {m} (D N mul mulN f) ↔ Intersections
  closed_with [ProjectSyntax.freeClosed, joinProperty_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    joinProperty_semantics hM]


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


interpret_project_formula common {m} (D N mul mulN f) ↔ Common
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionBaseMonoid.divides_semantics (M := M)]

def conservative {m : Nat} (D N mul mulN f : Fin m) : Project.Formula 1 m :=
  .conj (ProjectSyntax.encode id (Source.SetLanguage.injection f D N))
    (.conj (factorConservation N mulN f) (.conj (intersections D N mul mulN f) (common D N mul mulN f)))

interpret_project_formula conservative {m} (D N mul mulN f) ↔ Conservative
  closed_with [ProjectSyntax.freeClosed, factorConservation_freeClosed, intersections_freeClosed, common_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingSupportSize.injection_semantics (M := M), factorConservation_semantics hM, intersections_semantics hM,
    common_semantics hM]

end PPAC.Migration.ConstructionProbeConservativeSyntax
