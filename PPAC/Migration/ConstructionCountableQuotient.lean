/- Complete pinned ConcreteQuotients.Chain.countable_quotient_of_cells:174-198.
Actual original cell tower -> ONE countable reordered base -> all stabilizer
alignments -> the full tail-coset quotient and an internal injection into omega.
Original ground Choice is supplied by the EXISTING internal L interpretation. -/
import PPAC.Migration.ConstructionGermCosets

namespace PPAC.Migration.ConstructionCountableQuotient
ppac_model M in_universe u
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionComponentCofinal (Chain)
open ForcingSupportSize (Small Injection)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w zero one V GV e I R bottom S index cells D kappa traces Indices A r history outerF
      labels q root vertices chain : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hv : LeftCancelMonoid V GV e) (hc : Conical V GV e) (hJ : ConditionalJoins V GV)
    (hStages : ConstructionCellRestriction.Stages V GV e S)
    (hT : ConstructionFirstAppearance.Timeline hM V I R bottom S)
    (hIndex : ConstructionFirstAppearance.Index V I R bottom S index)
    (hCells : ConstructionStepCellSelection.Graph hM w zero one V GV e I R S cells)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV e I R S cells)
    (hData : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)
    (hGraph : ConstructionFlatStages.Graph history outerF kappa V zero traces I S)
    (hD : PureKuratowski.PairMember M bottom D S) (hDc : Small D w)
    (hX : ConstructionComponentCarrier.Carrier V labels GV q vertices)
    (hC : Chain w V labels GV q zero root vertices chain) (hq : Injection V labels q) :
    ∃ H Q pr, ConstructionGermCosets.Result w V labels GV q root chain H Q pr := by
  obtain ⟨base,_,hCount,hAligned⟩ := ConstructionCountableAlignments.construction hM hChoice
    hw hz hzw hv hc hJ hStages hT hIndex hCells hNew hData hGraph hD hDc hX hC hq
  exact ConstructionGermCosets.construction hM hw hzw hC hCount hAligned



end PPAC.Migration.ConstructionCountableQuotient
