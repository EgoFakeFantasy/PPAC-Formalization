import YesMetaZFC.SetTheory.Definitional.Project
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Assignment

namespace PPAC.Migration.ForcingSeparationAssignments
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The selection test binds the candidate pair, its condition, then its
child. All other slots come from the same base assignment. -/
def placed (base pairSlot conditionSlot childSlot pair result : M.Domain) : Prop :=
  ∃ child condition first second, I.Codes pair child condition ∧
    Senv_update_d I base pairSlot pair first ∧ Senv_update_d I first conditionSlot condition second ∧
    Senv_update_d I second childSlot child result

private def four {n} (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ

def placementBody {𝒞 : OrderedPairConvention} {n} (E base iz ip ic z f : Fin n) : Formula 1 n :=
  let steps : Formula 1 (n+4) := .conj (𝒞.code (.bound (four z)) (.bound 3) (.bound 2))
    (.conj (senv_update_m (𝒞 := 𝒞) (.bound (four base)) (.bound (four iz)) (.bound (four z)) (.bound 1))
      (.conj (senv_update_m (𝒞 := 𝒞) (.bound 1) (.bound (four ip)) (.bound 2) .newest)
        (senv_update_m (𝒞 := 𝒞) .newest (.bound (four ic)) (.bound 3) (.bound (four f)))))
  .conj (.mem (.bound f) (.bound E)) (.existsE (.existsE (.existsE (.existsE steps))))

private theorem placement_closed {n} (E base iz ip ic z f : Fin n) :
    (placementBody (𝒞 := 𝒞) E base iz ip ic z f).FreeClosed := by
  simp -implicitDefEqProofs [placementBody, Definitional.Formula.FreeClosed]

/-- The original inputs to the graph construction, before binding the graph. -/
def graphInputs {𝒞 : OrderedPairConvention} : Formula 1 8 :=
  .conj (Formula.isFunctionSpace 𝒞 (.bound 4) (.bound 5) (.bound 6))
    (.conj (.mem (.bound 3) (.bound 4)) (.conj (.mem (.bound 2) (.bound 5))
      (.conj (.mem (.bound 1) (.bound 5)) (.mem .newest (.bound 5)))))

theorem graph_inputs_closed : (graphInputs (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphInputs, Definitional.Formula.FreeClosed, Formula.isFunctionSpace]

/-- The original graph and its exact placement equation. -/
def graphOutput {𝒞 : OrderedPairConvention} : Formula 1 9 :=
  let atPair : Formula 1 11 := .iff (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (.conj (.mem (.bound 1) (.bound 10)) (placementBody (𝒞 := 𝒞) 7 6 5 4 3 1 0))
  .conj (Formula.isFunctionFromTo 𝒞 .newest (.bound 8) (.bound 5)) (.forallE (.forallE atPair))

theorem graph_output_closed : (graphOutput (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphOutput, Definitional.Formula.FreeClosed, placement_closed,
    Formula.isFunctionFromTo, Formula.orderedPairMem]

/-- Free bound slots are the domain U and the product X. The caller
supplies the assignment space, the actual parameter assignment and the
three slot numbers once for the entire product. -/
def graphLaw {𝒞 : OrderedPairConvention} : Formula 1 2 :=
  let row : Formula 1 8 := .imp (graphInputs (𝒞 := 𝒞)) (.existsE (graphOutput (𝒞 := 𝒞)))
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE row)))))

theorem graph_law_closed : (graphLaw (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphLaw, Definitional.Formula.FreeClosed, graph_inputs_closed, graph_output_closed]

end PPAC.Migration.ForcingSeparationAssignments
