import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingCodeSelection

namespace PPAC.Migration.ForcingSeparationTuple
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open YesMetaZFC.SetTheory SetTheory.Definitional.Project
set_option autoImplicit false
attribute [local implicit_reducible] SetTheory.signature FirstOrderSemantics.reduct

variable {N : FirstOrder.Structure.{0,0,0,0} ℒ}

private def given : Formula 1 4 := .conj (Formula.isOmega (.bound 2))
  (.conj (.mem (.bound 1) (.bound 2)) (Formula.isFunctionFromTo PureKuratowskiProject.convention .newest (.bound 1) (.bound 3)))

private theorem given_closed : given.FreeClosed := by
  simp -implicitDefEqProofs [given, Definitional.Formula.FreeClosed, Formula.isOmega, Formula.isFunctionFromTo]

private def input := ProjectDecode.reverse given given_closed
private abbrev inside {m} (i : Fin m) := Relativization.domain ConstructibleSource.domain i

/-- In the scope U,w,n,tuple, the very same four inputs meet the
antecedent of the donor assignment law inside L. -/
def ready : Source.Formula 1 := .all (.all (.all (input.imp
  ((inside 1).conj ((inside 2).conj ((inside 3).conj
     (Relativization.formula ConstructibleSource.domain input)))))))

end PPAC.Migration.ForcingSeparationTuple
