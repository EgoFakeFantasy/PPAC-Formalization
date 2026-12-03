/- Pinned CellReorder.countable_reordering:346-355.
Reuse the existing countable conservative dependency hull on s union the
original bottom, then the SAME actual reordered tower. Countability uses the
existing constructible ZFC ground; the final certificate is in nativeZF for
its L-relative sentence, not an extra Choice axiom in nativeZF. -/
import PPAC.Migration.ConstructionReordered

namespace PPAC.Migration.ConstructionCountableReordering
ppac_model M in_universe u
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionCellRestriction (Stages)
open ConstructionFirstAppearance (Timeline Index)
open ConstructionRealCuts (Subset)
open ForcingSupportSize (Small)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Result (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero V GV e I R bottom S s retained futures muls : M.Carrier .set) : Prop :=
  ConstructionReordered.Result hM w zero V GV e I R bottom zero S retained futures muls ∧
    Small retained w ∧ Subset s retained ∧ PureKuratowski.PairMember M bottom retained futures

/-- Original countable_reordering, with actual dependency graph and retained
carrier constructed here. The original bottom is included before taking hull. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w zero one V GV e I R bottom S index cells D s kappa traces Indices A r history outerF : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hv : LeftCancelMonoid V GV e) (hc : Conical V GV e) (hJ : ConditionalJoins V GV)
    (hStages : Stages V GV e S) (hT : Timeline hM V I R bottom S)
    (hIndex : Index V I R bottom S index)
    (hCells : ConstructionStepCellSelection.Graph hM w zero one V GV e I R S cells)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV e I R S cells)
    (hData : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)
    (hGraph : ConstructionFlatStages.Graph history outerF kappa V zero traces I S)
    (hD : PureKuratowski.PairMember M bottom D S) (hDc : Small D w)
    (hs : Subset s V) (hsc : Small s w) :
    ∃ retained futures muls, Result hM w zero V GV e I R bottom S s retained futures muls := by
  let P := KuratowskiZF.interpretation hM
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨seed,hSeed⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) s D
  obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF P w
  have hwc : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal P w w :=
    ⟨ExistingCardinalBounds.omega_cardinal_l P hZF hw,id,hId.1⟩
  have hSeedSmall := ExistingCardinalBounds.infinite_union_two_l P hZF hw hwc
    ((ForcingSupportSize.native_small hM s w).mp hsc)
    ((ForcingSupportSize.native_small hM D w).mp hDc) hSeed
  have hSeedV : Subset seed V := by
    intro x hx
    rcases (hSeed x).mp hx with hx | hx
    · exact hs x hx
    · exact (hStages bottom D hD).1 x hx
  obtain ⟨deps,hGlobal,hDeps⟩ := ConstructionGlobalDependencies.assembly hM hT hIndex hCells hNew
  obtain ⟨retained,B,G,inc,hCount,hSub,hRet,_,_,_,_,_,_,_,_,_,hClosed⟩ :=
    ConstructionCountableConservativeHull.exists_countable_conservative hM hChoice hw hv hc hJ
      hDeps hSeedV ((ForcingSupportSize.native_small hM seed w).mpr hSeedSmall)
  obtain ⟨futures,muls,hResult⟩ := ConstructionReordered.actual hM hw hz hzw hv hc hJ hStages
    hRet hT hIndex hCells hNew hGlobal hClosed hData hGraph
  refine ⟨retained,futures,muls,hResult,hCount,?_,?_⟩
  · exact fun x hx => hSub x ((hSeed x).mpr (Or.inl hx))
  · exact hResult.2.2.2.2.2.2 D hD (fun x hx => hSub x ((hSeed x).mpr (Or.inr hx)))


end PPAC.Migration.ConstructionCountableReordering
