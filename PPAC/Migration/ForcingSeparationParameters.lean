import PPAC.Migration.ForcingSeparationAssignments

namespace PPAC.Migration.ForcingSeparationParameters
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Inputs are the parameter graph on n, its internally finite length,
and omega. Return the entire assignment space, an extension of the actual
tuple, and the successive slots for the condition and the child. -/
def law {𝒞 : OrderedPairConvention} : Formula 1 2 :=
  -- original slots U, X; after the universal binders: tuple, n, w, U, X
  let given : Formula 1 5 := .conj (Formula.isOmega (.bound 2)) (.conj (.mem (.bound 1) (.bound 2))
    (Formula.isFunctionFromTo 𝒞 .newest (.bound 1) (.bound 3)))
  -- after E, base, ip, ic: ic, ip, base, E, tuple, n, w, U, X
  let keep : Formula 1 9 := .forallE (.forallE (.imp (.mem (.bound 1) (.bound 7))
    (.iff (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4))
          (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 6)))))
  let result : Formula 1 9 := .conj (Formula.isFunctionSpace 𝒞 (.bound 3) (.bound 6) (.bound 7))
    (.conj (.mem (.bound 2) (.bound 3)) (.conj (Formula.isSuccessor (.bound 1) (.bound 5))
    (.conj (Formula.isSuccessor .newest (.bound 1)) (.conj (.mem (.bound 1) (.bound 6))
    (.conj (.mem .newest (.bound 6)) keep)))))
  .forallE (.forallE (.forallE (.imp given (.existsE (.existsE (.existsE (.existsE result)))))))

theorem law_closed : (law (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [law, Definitional.Formula.FreeClosed, Formula.isOmega, Formula.isSuccessor,
    Formula.isFunctionSpace, Formula.isFunctionFromTo, Formula.orderedPairMem]

end PPAC.Migration.ForcingSeparationParameters
