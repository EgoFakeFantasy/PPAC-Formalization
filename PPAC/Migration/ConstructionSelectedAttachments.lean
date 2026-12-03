/- Pinned request_rangeAttachment and blockStage_step: consume the SAME
SelectedAt record and the actual terminal incoming/composite/range families.
No new tower, selected raw, or final legs are assumed or constructed elsewhere. -/
import PPAC.Migration.ConstructionMappedProbe
import PPAC.Migration.ConstructionMappedMerger
import PPAC.Migration.ConstructionActualBlocks

namespace PPAC.Migration.ConstructionSelectedAttachments
ppac_model M in_universe u
open ConstructionTowerHistory (Row Chart)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Recursive)
open ConstructionTowerMapSucc (SelectedAt)
open ConstructionRoundFields (ObjectFields MapFields)
open ConstructionProbePushout (Hom)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionRequestSchedule (ProbeCode MergerCode)
open ForcingSupportSize (MapsTo Injection)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingSupportedNames (Range)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def ProbeAt (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero D mul e a b d node W unit G O gen V GV unitV f g S R : M.Carrier .set) : Prop :=
  ∃ basePairs mulN inc baseInv fa fb fd mapped factorN terminalN targetN SN CN projectionN IN actN EN WN unitN GN KN PN ON genN H inv embedding,
      ConstructionRangeObject.Data w zero D V mul GV e unitV f S basePairs mulN inc baseInv ∧
      ConstructionMappedProbe.Data hM w zero a b d node W unit G O gen S mulN unitV f V GV unitV g R
        fa fb fd mapped factorN terminalN targetN SN CN projectionN IN actN EN WN unitN GN KN PN ON genN H inv embedding

def MergerAt (w n zero D mul e P W G unit O roots V GV unitV f g S R : M.Carrier .set) : Prop :=
  ∃ basePairs mulN inc baseInv PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding,
      ConstructionRangeObject.Data w zero D V mul GV e unitV f S basePairs mulN inc baseInv ∧
      ConstructionMappedMerger.Data w n zero P W G unit O roots S mulN unitV f V GV unitV g R
        PN CN LN projectionN AN WN TN BN GN unitN ON rootsN H inv embedding

/-- Preserve the actual original request map and branch; add the constructed
range attachment without erasing the source request or raw root field. -/
def Attached (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one request N mulN eN markN f W G unit O roots V GV unitV leg nextLeg S R : M.Carrier .set) : Prop :=
  (∃ a b node fa fb mapped, ProbeCode zero a b node request ∧
    PureKuratowski.PairMember M a fa f ∧ PureKuratowski.PairMember M b fb f ∧ NodeMap node f mapped ∧
    ProbeAt hM w zero N mulN eN fa fb markN mapped W unit G O roots V GV unitV leg nextLeg S R) ∨
  ∃ n P PN, MergerCode one n P request ∧ ConstructionMergerPrescriptionMap.Graph P f PN ∧
    MergerAt w n zero N mulN eN PN W G unit O roots V GV unitV leg nextLeg S R

theorem from_provenance (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one request D mul N mulN eN markN f W G unit markW O base roots V GV unitV leg nextLeg S R : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w) (hne : zero ≠ one)
    (hm : LeftCancelMonoid N mulN eN) (hJ : ConditionalJoins N mulN)
    (hmark : (Project.FirstOrderSemantics.reduct M).mem markN N) (hmarkne : markN ≠ eN)
    (hmW : LeftCancelMonoid W G unit) (hO : MapsTo N W O)
    (hDone : ConstructionRoundSelection.Done w D mul zero one request W G markW O base roots)
    (hSource : ConstructionRoundSource.Provenance hM w zero one request N mulN eN markN f W G unit O roots)
    (hv : LeftCancelMonoid V GV unitV) (hc : Conical V GV unitV) (hJV : ConditionalJoins V GV)
    (hf : Hom N V mulN GV eN unitV leg) (hCons : Conservative N V mulN GV leg) (hRange : Range N leg S)
    (hg : Hom W V G GV unit unitV nextLeg) (hInj : Injection W V nextLeg)
    (hOld : NodeMap O nextLeg leg) (hTerminalRange : Range W nextLeg R) :
    Attached hM w zero one request N mulN eN markN f W G unit O roots V GV unitV leg nextLeg S R := by
  rcases hSource with ⟨a,b,node,fa,fb,mapped,hCode,hfa,hfb,hMap,hSource⟩ | ⟨n,P,PN,hCode,hMap,hSource⟩
  · exact Or.inl ⟨a,b,node,fa,fb,mapped,hCode,hfa,hfb,hMap,
      ConstructionMappedProbe.construction hM hw hz hzw hm hJ hmark hmarkne hO hSource hv hc hJV hf hCons hRange hg hInj hOld hTerminalRange⟩
  · rcases hDone with ⟨a,b,node,hProbe,_⟩ | ⟨n',P',hCode',hDone,_⟩
    · exact False.elim (ConstructionRequestSchedule.code_disjoint hne hProbe hCode)
    · obtain ⟨en,ep⟩ := ConstructionRequestSchedule.merger_code_injective hCode hCode'
      subst n'; subst P'
      have hValid := hSource.2.1
      obtain ⟨C,L,projection,A,T,B,hA⟩ := ConstructionExecutedCellPresentation.merger hM hw hz hzw hm hO hDone.1 hSource
      exact Or.inr ⟨n,P,PN,hCode,hMap,
        ConstructionMappedMerger.construction hM hw hz hzw hA hValid hmW hJ hv hc hJV hf hCons hRange hg hInj hOld hTerminalRange⟩

/-- Every original SelectedAt field remains unchanged. The two additional
legs are taken from the SAME already constructed Out family. -/
def At (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one Schedule history F i j raw V GV unitV Out A0 A1 : M.Carrier .set) : Prop :=
  ∃ request N mulN eN markN HN CN K f W G unitW markW HL LC NewOut base O roots leg nextLeg,
    PureKuratowski.PairMember M i request Schedule ∧
    Row history i N mulN eN markN HN CN K f i ∧
    Row history j W G unitW markW HL LC NewOut base j ∧
    ConstructionRoundSelection.Picked hM w Q R top zero one D mul e mark H C
      N mulN eN markN HN CN f request raw ∧
    ConstructionRoundSelection.Pack W G unitW markW HL LC O base roots raw ∧
    ConstructionRoundStep.Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f
      W G unitW markW HL LC O base ∧
    ConstructionRoundSelection.Done w D mul zero one request W G markW O base roots ∧
    Product F i j O ∧ ConstructionRoundSource.Provenance hM w zero one request N mulN eN markN f W G unitW O roots
    ∧ PureKuratowski.PairMember M i leg Out ∧ PureKuratowski.PairMember M j nextLeg Out ∧ Range N leg A0 ∧ Range W nextLeg A1 ∧
    Attached hM w zero one request N mulN eN markN f W G unitW O roots V GV unitV leg nextLeg A0 A1

theorem of_selected (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one u J Schedule history P F E Domains
      last T GT eT markT HT CT L baseT V GV unitV markV HV CV after Out Images i j raw A0 A1 : M.Carrier .set}
    (hCtx : Context hM w Q R top D mul e mark H C zero one u J Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one J Schedule J history)
    (hMatrix : ConstructionTowerTransitions.Matrix J history zero P F)
    (hChart : Chart 0 J history Domains)
    (hLast : (Project.FirstOrderSemantics.reduct M).SuccessorOf J last)
    (hRowLast : Row history last T GT eT markT HT CT L baseT last)
    (hV : ObjectFields hM w Q R top V GV unitV markV HV CV)
    (hAfter : MapFields hM w Q T V GT GV eT unitV markT markV HT CT HV CV after)
    (hBlock : ConstructionBlockStages.Result J E Domains F L after V Out Images)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf j i)
    (hSelected : SelectedAt hM w Q R top D mul e mark H C zero one Schedule history F i j raw)
    (hA0 : PureKuratowski.PairMember M i A0 Images) (hA1 : PureKuratowski.PairMember M j A1 Images) :
    At hM w Q R top D mul e mark H C zero one Schedule history F i j raw V GV unitV Out A0 A1 := by
  have hv := ConstructionTowerIterationValidity.recursive_valid hM hCtx hRec (fun _ h => h)
  have hl := hLast.predecessor_mem
  have hStageLast := hv.2.1 last hl T GT eT markT HT CT L baseT hRowLast
  obtain ⟨next,identity,hNext,hFn,_,_⟩ := hStageLast.2.2.2
  have en : next = J := (ModelTransfer.extensionality hM).eq_of_same_members next J (fun x => (hNext x).trans (hLast x).symm)
  subst next
  obtain ⟨hw,_,_,_,hone,_,_,hz,hzw,_,_,_⟩ := hCtx
  obtain ⟨request,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,roots,
    hRequest,hRowI,hRowJ,hPicked,hRaw,hStep,hDone,hProd,hSource⟩ := hSelected
  have hObj := (hv.2.1 i hi N mulN eN markN HN CN K f hRowI).1
  have hBefore : ConstructionTowerTransitions.Before i j := Or.inl hs.predecessor_mem
  have hDi := (hChart.2 i N).mpr ⟨hi,ConstructionTowerValidity.row_field 0 hRowI⟩
  have hDj := (hChart.2 j W).mpr ⟨hj,ConstructionTowerValidity.row_field 0 hRowJ⟩
  obtain ⟨li,hli,_⟩ := hFn.2 i hi
  obtain ⟨lj,hlj,_⟩ := hFn.2 j hj
  have hMi := (hv.2.2.1 i last N mulN eN markN HN CN K f T GT eT markT HT CT L baseT li hi hl
    (ConstructionActualBlocks.before_last hM hLast hi) hRowI hRowLast hli).1
  have hMj := (hv.2.2.1 j last W G unitW markW HL LC NewOut base T GT eT markT HT CT L baseT lj hj hl
    (ConstructionActualBlocks.before_last hM hLast hj) hRowJ hRowLast hlj).1
  have hWeights := hBlock.2.1
  have hComposites := hBlock.2.2.1
  have hRanges := hBlock.2.2.2.2.1
  obtain ⟨leg,hleg,_⟩ := hWeights.1.2 i hi
  obtain ⟨nextLeg,hnextLeg,_⟩ := hWeights.1.2 j hj
  have hCi := hComposites i li leg hi hli hleg
  have hCj := hComposites j lj nextLeg hj hlj hnextLeg
  have hMapi := ConstructionRoundFields.map_comp hM hStageLast.1.1 hV.1 hMi hAfter (hWeights.2 i N leg hi hDi hleg) hCi
  have hMapj := ConstructionRoundFields.map_comp hM hStageLast.1.1 hV.1 hMj hAfter (hWeights.2 j W nextLeg hj hDj hnextLeg) hCj
  have hOj := (ConstructionTowerTransitions.matrix_at hv.1 hMatrix hi hj hBefore (ConstructionTowerValidity.row_field 6 hRowJ)).mp hProd
  have hInner := hv.2.2.2.1 i j last NewOut L O lj li hi hj hl hBefore
    (ConstructionActualBlocks.before_last hM hLast hj) (ConstructionTowerValidity.row_field 6 hRowJ)
    (ConstructionTowerValidity.row_field 6 hRowLast) hOj hlj hli
  have hOld := ConstructionRoundFields.node_comp hCj hInner hCi
  have hR0 := ConstructionBlockStages.range_at hChart.1 hWeights.1 hRanges hDi hleg hA0
  have hR1 := ConstructionBlockStages.range_at hChart.1 hWeights.1 hRanges hDj hnextLeg hA1
  have hAttached := from_provenance hM hw hz hzw (ConstructionRequestSchedule.zero_ne_one hz hone)
    hObj.1 hObj.2.2.1 hObj.2.2.2.1 hObj.2.2.2.2.1 hStep.1.1.1 hStep.1.2.1.1.1.1 hDone hSource
    hV.1 hV.2.1 hV.2.2.1 ⟨hMapi.1.1.1,hMapi.2.2.1,hMapi.2.1⟩ hMapi.1 hR0
    ⟨hMapj.1.1.1,hMapj.2.2.1,hMapj.2.1⟩ hMapj.1.1 hOld hR1
  exact ⟨request,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,roots,leg,nextLeg,
    hRequest,hRowI,hRowJ,hPicked,hRaw,hStep,hDone,hProd,hSource,hleg,hnextLeg,hR0,hR1,hAttached⟩

theorem map_succ (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one u J Schedule history P F E Domains
      last T GT eT markT HT CT L baseT V GV unitV markV HV CV after Out Images i j A0 A1 : M.Carrier .set}
    (hCtx : Context hM w Q R top D mul e mark H C zero one u J Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one J Schedule J history)
    (hMatrix : ConstructionTowerTransitions.Matrix J history zero P F)
    (hChart : Chart 0 J history Domains)
    (hLast : (Project.FirstOrderSemantics.reduct M).SuccessorOf J last)
    (hRowLast : Row history last T GT eT markT HT CT L baseT last)
    (hV : ObjectFields hM w Q R top V GV unitV markV HV CV)
    (hAfter : MapFields hM w Q T V GT GV eT unitV markT markV HT CT HV CV after)
    (hBlock : ConstructionBlockStages.Result J E Domains F L after V Out Images)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf j i)
    (hA0 : PureKuratowski.PairMember M i A0 Images) (hA1 : PureKuratowski.PairMember M j A1 Images) :
    ∃ raw, SelectedAt hM w Q R top D mul e mark H C zero one Schedule history F i j raw ∧
      At hM w Q R top D mul e mark H C zero one Schedule history F i j raw V GV unitV Out A0 A1 := by
  obtain ⟨raw,hSelected⟩ := ConstructionTowerMapSucc.map_succ_selected hM hCtx hRec hMatrix hi hj hs
  exact ⟨raw,hSelected,of_selected hM hCtx hRec hMatrix hChart hLast hRowLast hV hAfter hBlock hi hj hs hSelected hA0 hA1⟩

end PPAC.Migration.ConstructionSelectedAttachments
