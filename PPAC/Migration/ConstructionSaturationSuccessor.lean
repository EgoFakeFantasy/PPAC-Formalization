/- Pinned CompleteRounds.Saturation.step / succIso / map_succ.
Read the actual current row, execute the SAME selected complete round,
compose ALL old incoming legs and the original base inclusion, and append
the new actual row using the existing full Valid-preservation theorem. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionSaturationStep

namespace PPAC.Migration.ConstructionSaturationSuccessor
ppac_model M in_universe u
open ConstructionTowerHistory (Row Field Chart Charts)
open ConstructionTowerValidity (Valid row_field)
open ConstructionRoundFields (ObjectFields MapFields Profiles)
open ConstructionTowerSuccessor (Graph SelfExtension)
open ConstructionDirectedWeightData (WeightFamily)
open ConstructionProbeMappedPath (NodeMap)
open ForcingConditionGraphs (FunctionOn)
open ForcingSupportSize (MapsTo Small)
set_option maxRecDepth 8192

def Value (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu J S prev output : M.Carrier .set) : Prop :=
  ∃ Domains N mulN eN markN HN CN L f next raw Requests W G unitW markW HW CW O Out baseW identity NewDomains NewOut,
    Chart 0 J S Domains ∧ Row S prev N mulN eN markN HN CN L f prev ∧
    (Project.FirstOrderSemantics.reduct M).SuccessorOf J prev ∧
    (Project.FirstOrderSemantics.reduct M).SuccessorOf next J ∧
    ConstructionSaturationStep.Picked hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    ConstructionSaturationStep.Candidate hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    ConstructionRoundSelection.Pack W G unitW markW HW CW O Requests zero raw ∧
    Graph J Domains L O W Out ∧ WeightFamily J Domains W Out ∧ ConstructionTowerSuccessor.SuccessorEquation J L N O Out ∧ NodeMap f O baseW ∧
    MapFields hM w Q D W mul G e unitW mark markW H C HW CW baseW ∧
    SelfExtension J next Domains Out W identity NewDomains NewOut ∧
    ConstructionRoundSelection.Pack W G unitW markW HW CW NewOut baseW J output

model_theorem value_unique ⟪constructibleOrderModel⟫
    {w Q R top D mul e mark H C zero one K mu J S prev x y : M.Carrier .set}
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hx : Value hM w Q R top D mul e mark H C zero one K mu J S prev x)
    (hy : Value hM w Q R top D mul e mark H C zero one K mu J S prev y) : x = y := by
  obtain ⟨Domains,N,mulN,eN,markN,HN,CN,L,f,next,raw,Requests,W,G,unitW,markW,HW,CW,O,Out,baseW,
    identity,NewDomains,NewOut,hChart,hRow,hSucc,hNext,hPicked,_,hRaw,hGraph,hOut,_,hBase,hMap,hSelf,hPack⟩ := hx
  obtain ⟨Domains',N',mulN',eN',markN',HN',CN',L',f',next',raw',Requests',W',G',unitW',markW',HW',CW',O',Out',baseW',
    identity',NewDomains',NewOut',hChart',hRow',_,hNext',hPicked',_,hRaw',hGraph',hOut',_,hBase',hMap',hSelf',hPack'⟩ := hy
  have eq := ConstructionTowerHistory.chart_unique hM 0 hChart' hChart
  subst Domains'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := ConstructionTowerHistory.row_unique hV.1.1 hRow hRow'
  have eq := (ModelTransfer.extensionality hM).eq_of_same_members next' next
    (fun z => (hNext' z).trans (hNext z).symm)
  subst next'
  have eq := ConstructionSaturationStep.picked_unique hM hOrder hPicked' hPicked
  subst raw'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := ConstructionRoundSelection.pack_injective hRaw hRaw'
  have hp : (Project.FirstOrderSemantics.reduct M).mem prev J := by
    obtain ⟨code,hcode,_⟩ := hRow
    exact ForcingConditionGraphs.function_input hV.1.1 hcode
  obtain ⟨_,_,_,domain,id,hDomain,hL,_,_⟩ := hV.2.1 prev hp N mulN eN markN HN CN L f hRow
  have eqDomain := (ModelTransfer.extensionality hM).eq_of_same_members domain J
    (fun z => (hDomain z).trans (hSucc z).symm)
  subst domain
  have rel {A} (hA : FunctionOn J A) :
      (Project.FirstOrderSemantics.reduct M).IsSetRelation (KuratowskiZF.interpretation hM) A := by
    intro p hp
    obtain ⟨i,v,_,hc⟩ := hA.1 p hp
    exact ⟨i,v,hc⟩
  have eqOut : Out = Out' := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM) (rel hOut.1) (rel hOut'.1)
    intro i z
    constructor
    · intro hz
      obtain ⟨z',hz',_⟩ := hOut'.1.2 i ((hGraph i z).mp hz).1
      have eq := ConstructionTowerSuccessor.value_unique hM hChart.1 hL ((hGraph i z).mp hz).2 ((hGraph' i z').mp hz').2
      exact eq.symm ▸ hz'
    · intro hz
      obtain ⟨z',hz',_⟩ := hOut.1.2 i ((hGraph' i z).mp hz).1
      have eq := ConstructionTowerSuccessor.value_unique hM hChart.1 hL ((hGraph' i z).mp hz).2 ((hGraph i z').mp hz').2
      exact eq.symm ▸ hz'
  subst Out'
  have eqBase : baseW = baseW' :=
    Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
      ((ForcingSupportSize.native_mapsTo hM D W baseW).mp hMap.1.1.1).1.1
      ((ForcingSupportSize.native_mapsTo hM D W baseW').mp hMap'.1.1.1).1.1
      (fun a b => (hBase a b).trans (hBase' a b).symm)
  subst baseW'
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionTowerCanonicalLimit.self_unique hM hSelf hSelf'
  exact ConstructionTowerCanonicalLimit.packet_unique hM hPack hPack'

model_theorem exists_value ⟪orderedModelWithDirectedChoice⟫
    {w Q R top D mul e mark H C zero one u K mu J S prev : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hKSmall : Small K mu)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf J prev)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hSmall : ConstructionTowerCardinality.AllSmall J S mu) :
    ∃ output, Value hM w Q R top D mul e mark H C zero one K mu J S prev output ∧
      (∀ other, Value hM w Q R top D mul e mark H C zero one K mu J S prev other → other = output) ∧
      ∃ next S', ConstructionTowerAppend.Append J S output next S' ∧
        Valid hM w Q R top D mul e mark H C next S' ∧
        ConstructionTowerCardinality.AllSmall next S' mu := by
  have hp := hSucc.predecessor_mem
  obtain ⟨N,mulN,eN,markN,HN,CN,L,f,hRow⟩ := hV.1.2 prev hp
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,_⟩ :=
    ConstructionTowerDiagram.exists_data hM zero hJ hV
  obtain ⟨hObjN,hBase,hBaseProfiles,hL,hStable,hFull,hProfiles,hNatural,_⟩ :=
    ConstructionTowerHistorySuccessor.parents hM hV hSucc hCharts hE hF hRow
  have hNsize := hSmall prev hp N (row_field 0 hRow)
  obtain ⟨raw,hPicked,hCandidate,_⟩ := ConstructionSaturationStep.exists_step hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObjN hz hzw hK hmu hpow hNsize hKSmall
  have hCandidateCopy := hCandidate
  obtain ⟨Requests,W,G,unitW,markW,HW,CW,O,hRaw,hCarrier,hObjW,hO,hOProfiles,hWsize,hProbes,hMergers⟩ := hCandidateCopy
  obtain ⟨baseW,hBaseMap,hBaseGraph⟩ := ConstructionProbeMappedPath.exists_node_map hM hBase.1.1.1 hO.1.1.1
  have hBaseFields := ConstructionRoundFields.map_comp hM hObjN.1 hObjW.1 hBase hO hBaseMap hBaseGraph
  have hBaseProfilesW := ConstructionRoundFields.profiles_comp hBaseGraph hBaseProfiles hOProfiles
  obtain ⟨Out,hGraph,hOut,hComp,_⟩ := ConstructionTowerSuccessor.exists_family hM hCharts.1.1 hL hO.1.1.1
  have hStableW := ConstructionTowerSuccessor.stable_comp hL hStable hComp
  have hFullW := ConstructionTowerSuccessor.full_legs_comp hM hObjN.1 hObjW.1 hL hOut hComp hFull hO
  have hProfilesW := ConstructionTowerSuccessor.profile_legs_comp hL hComp hProfiles hOProfiles
  have hNaturalW := ConstructionTowerSuccessor.base_natural_comp hL.1 hComp hNatural hBaseGraph
  obtain ⟨next,hNext⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) J
  have hNextOrd := KP.successor_isOrdinal (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) hJ hNext
  obtain ⟨identity,NewDomains,NewOut,hSelf⟩ :=
    ConstructionTowerSuccessor.exists_self_extension hM hJ hNextOrd hNext hCharts.1.1 hOut
  obtain ⟨output,hPack⟩ := ConstructionRoundSelection.pack_exists hM W G unitW markW HW CW NewOut baseW J
  have hValue : Value hM w Q R top D mul e mark H C zero one K mu J S prev output :=
    ⟨Domains,N,mulN,eN,markN,HN,CN,L,f,next,raw,Requests,W,G,unitW,markW,HW,CW,O,Out,baseW,
      identity,NewDomains,NewOut,hCharts.1,hRow,hSucc,hNext,hPicked,hCandidate,hRaw,hGraph,hOut,ConstructionTowerSuccessor.successor_equation hM hCharts.1.1 hOut hComp hO.1.1.1,hBaseGraph,hBaseFields,hSelf,hPack⟩
  obtain ⟨next',S',hAppend⟩ := ConstructionTowerAppend.exists_append hM hJ hV.1.1 output
  have eq := (ModelTransfer.extensionality hM).eq_of_same_members next' next
    (fun z => (hAppend.1 z).trans (hNext z).symm)
  subst next'
  have hValid := ConstructionTowerAppend.preserves hM hJ hV hR (ConstructionRealCuts.principal_cut hM hw hQ ((hQ u).mpr ⟨one,one,hCoordinates⟩) hTop)
    hCharts hE hF hObjW hBaseFields hBaseProfilesW hOut hStableW hFullW hProfilesW hNaturalW hSelf hPack hAppend
  have hSmall' := ConstructionTowerCardinality.append_small hV.1.1 hSmall hPack hWsize hAppend
  exact ⟨output,hValue,fun other hOther => value_unique hM hOrder hV hOther hValue,
    next,S',hAppend,hValid,hSmall'⟩

project_model value {m} (w Q R top D mul e mark H C zero one K mu J S prev output) ↔ Value hM
  atom_rules [
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields)]
  using [ConstructionTowerHistory.chart 0, ConstructionTowerHistory.row, project_shape_rule isSuccessor,
    ConstructionSaturationStep.picked, ConstructionSaturationStep.candidate, ConstructionRoundSelection.pack,
    ConstructionTowerSuccessor.graph, ConstructionDirectedWeightData.weightFamily,
    ConstructionTowerSuccessor.successorEquation, ConstructionProbeMappedPathSyntax.nodeMap,
    ConstructionRoundStepSyntax.mapFields, ConstructionTowerSuccessor.selfExtension]



end PPAC.Migration.ConstructionSaturationSuccessor
