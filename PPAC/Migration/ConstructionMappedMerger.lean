/- Pinned BlockTowers.Cell.rangeAttachment, Merger branch.
Keep the original executed presentation fixed. Construct only its mapped
presentation, then reuse the actual conservative simulation, its inverse and
literal terminal-range identification. No replacement source cell is chosen. -/
import PPAC.Migration.ConstructionRangeObject
import PPAC.Migration.ConstructionMergerWordCancellation
import PPAC.Migration.ConstructionMergerWordTransport

namespace PPAC.Migration.ConstructionMappedMerger
ppac_model M in_universe u
open ConstructionMergerPushout (Presentation)
open ConstructionProbePushout (Hom SquareComm)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ForcingSupportSize (Injection)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingSupportedNames (Range)
open ForcingConditionGraphs (InverseGraph)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Retain the monoid and conicality already proved by the existing word
producer while packaging its SAME word, product, old map and roots. -/
theorem exists_conical_presentation (hM : FirstOrder.Theory.Models M nativeZF)
    {w n zero D mul e P : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hc : Conical D mul e)
    (hP : ConstructionMergerRelations.Prescription n D P)
    (hValid : ConstructionMergerRelations.Valid n D mul P) :
    ∃ C L projection A W T B G unit O roots,
      Presentation w n zero D mul e P C L projection A W T B G unit O roots ∧
      LeftCancelMonoid W G unit ∧ Conical W G unit := by
  obtain ⟨C,L,projection,K,A,W,I,T,B,G,unit,hParent,hUnit,hmW,hcW⟩ :=
    ConstructionMergerWordCancellation.exists_system hM hw hz hzw hm hc hP hValid
  obtain ⟨hC,hp,hL,hProjection,hEq,_,_,hAction,_,hCopy,hW,_,_,hWordAction,_,hB,hG,hProduct⟩ := hParent
  obtain ⟨O,hO,hOG⟩ := ConstructionMergerOldEmbedding.exists_old_graph hM hz hzw hW
  have hOH : Hom D W mul G e unit O := ⟨hO.1,(hOG e unit).mpr hUnit,
    ConstructionMergerOldEmbedding.preserves_products hOG hWordAction hProduct⟩
  obtain ⟨roots,hRootsMap,hRoots⟩ := ConstructionMergerRoots.exists_root_graph hM hw hz hzw hm hW hC hp hUnit
  exact ⟨C,L,projection,A,W,T,B,G,unit,O,roots,
    ⟨hm,hP,hC,hL,hp,hProjection,hEq,hAction,hCopy,hW,hWordAction,hProduct,hUnit,
      hmW.1,hmW.2.2,hB,hG,hOG,hOH,hRootsMap,hRoots⟩,hmW,hcW⟩

/-- The mapped cell and its actual simulation/identification. The original
source W/G/unit/O/roots and literal ranges N/R are parameters, not rebuilt. -/
def Data (w n zero P W G unit O roots N mulN eN f V GV unitV g R
    PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding : M.Carrier .set) : Prop :=
  ConstructionMergerPrescriptionMap.Graph P f PN ∧
    ConstructionMergerRelations.Valid n N mulN PN ∧
    Presentation w n zero N mulN eN PN CN LN projectionN AN WN TN BN GN unitN ON rootsN ∧
    LeftCancelMonoid WN GN unitN ∧ Conical WN GN unitN ∧
    Hom W WN G GN unit unitN H ∧ Conservative W WN G GN H ∧
    SquareComm O f H ON ∧ NodeMap roots H rootsN ∧ Range W H WN ∧
    Hom WN W GN G unitN unit inv ∧ InverseGraph H inv ∧
    Hom WN V GN GV unitN unitV embedding ∧ Injection WN V embedding ∧
    NodeMap inv g embedding ∧ ConstructionAttachmentCoefficients.OldFixed ON embedding ∧
    Range WN embedding R

/-- Source d.map e / simulationEquiv / s.symm.trans g.rangeEquiv, with all
mapped data constructed and the actual source presentation held fixed. -/
theorem range_attachment (hM : FirstOrder.Theory.Models M nativeZF)
    {w n zero D mul e P C L projection A W T B G unit O roots N mulN eN f V GV unitV g R : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hA : Presentation w n zero D mul e P C L projection A W T B G unit O roots)
    (hValid : ConstructionMergerRelations.Valid n D mul P)
    (hmW : LeftCancelMonoid W G unit) (hJ : ConditionalJoins D mul)
    (hmN : LeftCancelMonoid N mulN eN) (hcN : Conical N mulN eN)
    (hf : Hom D N mul mulN e eN f) (hCons : Conservative D N mul mulN f)
    (hRange : Range D f N)
    (hg : Hom W V G GV unit unitV g) (hInj : Injection W V g)
    (hOld : NodeMap O g f) (hTerminalRange : Range W g R) :
    ∃ PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding,
      Data w n zero P W G unit O roots N mulN eN f V GV unitV g R
        PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding := by
  obtain ⟨PN,hPNGraph,hMap,hPN,hValidIff,_,_⟩ :=
    ConstructionMergerPrescriptionMap.exists_system hM hA.monoid hmN hA.prescription hCons hf.2.2 hJ
  have hValidN := hValidIff.mpr hValid
  obtain ⟨CN,LN,projectionN,AN,WN,TN,BN,GN,unitN,ON,rootsN,hB,hmWN,hcWN⟩ :=
    exists_conical_presentation hM hw hz hzw hmN hcN hPN hValidN
  obtain ⟨H,hH,hComm,hRoots⟩ :=
    ConstructionMergerPushout.exists_simulation hM hA hB hw hz hzw hf hMap
  have hConH := ConstructionMergerWordTransport.simulation_conservative hA hB hM hw hz hzw
    hCons hf.2.2 hf.2.1 hMap hJ hH hComm hRoots
  obtain ⟨hOnto,inv,hInv,hInverse⟩ := ConstructionCellSimulationEquiv.merger_equiv hM
    hw hz hzw hA hB hmW hmWN hH hConH.1 hRange hComm hRoots
  obtain ⟨embedding,hEmb,hEmbInj,hComp,hFixed,hExactRange⟩ :=
    ConstructionCellSimulationEquiv.range_identification hM hA.old_hom.1 hB.old_hom.1
      hH hInv hInverse hg hInj hRange hOld hComm hTerminalRange
  exact ⟨PN,CN,LN,projectionN,AN,WN,TN,BN,GN,unitN,ON,rootsN,H,inv,embedding,
    hPNGraph,hValidN,hB,hmWN,hcWN,hH,hConH,hComm,hRoots,hOnto,hInv,hInverse,
    hEmb,hEmbInj,hComp,hFixed,hExactRange⟩

/-- Discharge the target-range object and its conservative base change with
ConstructionRangeObject. The original presentation and both literal ranges
remain fixed throughout the entire source rangeAttachment construction. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w n zero D mul e P C L projection A W T B G unit O roots V GV unitV f g N R : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hA : Presentation w n zero D mul e P C L projection A W T B G unit O roots)
    (hValid : ConstructionMergerRelations.Valid n D mul P)
    (hmW : LeftCancelMonoid W G unit) (hJ : ConditionalJoins D mul)
    (hv : LeftCancelMonoid V GV unitV) (hc : Conical V GV unitV) (hJV : ConditionalJoins V GV)
    (hf : Hom D V mul GV e unitV f) (hCons : Conservative D V mul GV f)
    (hRange : Range D f N)
    (hg : Hom W V G GV unit unitV g) (hInj : Injection W V g)
    (hOld : NodeMap O g f) (hTerminalRange : Range W g R) :
    ∃ basePairs mulN inc baseInv PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding,
      ConstructionRangeObject.Data w zero D V mul GV e unitV f N basePairs mulN inc baseInv ∧
      Data w n zero P W G unit O roots N mulN unitV f V GV unitV g R
        PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding := by
  obtain ⟨basePairs,mulN,inc,baseInv,hBase⟩ :=
    ConstructionRangeObject.construction hM hA.monoid hJ hv hc hJV hf hCons hRange
  have hKeep := hBase
  obtain ⟨_,_,_,_,hmN,hcN,_,_,_,_,hfN,hConsN,_,_,_,_,_⟩ := hBase
  obtain ⟨PN,CN,LN,projectionN,AN,WN,TN,BN,GN,unitN,ON,rootsN,H,inv,embedding,hData⟩ :=
    range_attachment hM hw hz hzw hA hValid hmW hJ hmN hcN hfN hConsN hRange hg hInj hOld hTerminalRange
  exact ⟨basePairs,mulN,inc,baseInv,PN,CN,LN,projectionN,AN,WN,TN,BN,GN,unitN,ON,rootsN,H,inv,embedding,hKeep,hData⟩

end PPAC.Migration.ConstructionMappedMerger
