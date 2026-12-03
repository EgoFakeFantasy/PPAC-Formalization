/- Pinned ConstructionIteration / Round.underFunctor: BOTH ACTUAL
accepted case values extend the same history and preserve FULL Valid.
Consume existing Result/Extended weighted fan and self-identity equations.
No output validity or arbitrary replacement fan is assumed. -/
import PPAC.Migration.ConstructionTowerAppend

namespace PPAC.Migration.ConstructionTowerHistoryClosure
ppac_model M in_universe u
open ConstructionTowerValidity (Valid)
open ConstructionTowerAppend (Append)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C J S zero one request prev output : M.Carrier .set}

def Continues (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C J S output : M.Carrier .set) : Prop :=
  ∃ next S', Append J S output next S' ∧ Valid hM w Q R top D mul e mark H C next S'

theorem limit_preserves (hM : FirstOrder.Theory.Models M nativeZF)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R) (hTop : ConstructionRealCuts.Cut hM w Q top)
    (hValue : ConstructionTowerHistoryLimit.Value hM w Q R top D mul e mark H C J S zero output) :
    Continues hM w Q R top D mul e mark H C J S output := by
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,
    W,G,unitW,markW,HL,LC,Out,base,next,identity,NewDomains,NewOut,hResult,hNext,hSelf,hPack⟩ := hValue
  obtain ⟨rep,projection,B,hRep,hp,hCar,hProj,hB,hG,hGraph,hUnit,hMark,hWeights,
    hObj,hKC,hFull,hProfiles,hBase,hNatural,hBaseProfiles,hColimit,hCard,hUnique⟩ := hResult
  obtain ⟨next',S',hAppend⟩ := ConstructionTowerAppend.exists_append hM hJ hV.1.1 output
  have eqNext := (ModelTransfer.extensionality hM).eq_of_same_members next' next
    (fun x => (hAppend.1 x).trans (hNext x).symm)
  subst next'
  exact ⟨next,S',hAppend,ConstructionTowerAppend.preserves hM hJ hV hR hTop
    hCharts hE hF hObj hBase hBaseProfiles hKC.1 hKC.2.1 hFull hProfiles hNatural hSelf hPack hAppend⟩

theorem successor_preserves (hM : FirstOrder.Theory.Models M nativeZF)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R) (hTop : ConstructionRealCuts.Cut hM w Q top)
    (hValue : ConstructionTowerHistorySuccessor.Value hM w Q R top D mul e mark H C
      zero one request prev J S output) :
    Continues hM w Q R top D mul e mark H C J S output := by
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
    N,mulN,eN,markN,HN,CN,K,f,next,hCharts,hE,hF,hRow,hNext,
    raw,W,G,unitW,markW,HL,LC,O,base,roots,Out,identity,NewDomains,NewOut,
    hExt,hRaw,hGraph,hOut,hSelf,hPack⟩ := hValue
  obtain ⟨_,W0,G0,unit0,mark0,H0,C0,O0,base0,roots0,Out0,hRaw0,hStep,_,hGraph0,hOut0,
    _,hStable,hFull,hProfiles,hNatural,_,hUnique,_⟩ := hExt
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    ConstructionRoundSelection.pack_injective hRaw0 hRaw
  have eqOut := hUnique Out hOut.1 hGraph
  subst Out0
  have hprev : (Project.FirstOrderSemantics.reduct M).mem prev J := by
    obtain ⟨code,hc,_⟩ := hRow
    exact ForcingConditionGraphs.function_input hV.1.1 hc
  have hBaseProfiles := (hV.2.1 prev hprev N mulN eN markN HN CN K f hRow).2.2.1
  obtain ⟨next',S',hAppend⟩ := ConstructionTowerAppend.exists_append hM hJ hV.1.1 output
  have eqNext := (ModelTransfer.extensionality hM).eq_of_same_members next' next
    (fun x => (hAppend.1 x).trans (hNext x).symm)
  subst next'
  exact ⟨next,S',hAppend,ConstructionTowerAppend.preserves hM hJ hV hR hTop hCharts hE hF
    hStep.1.1 hStep.2.2.1 (hStep.2.2.2 hBaseProfiles)
    hOut hStable hFull hProfiles hNatural hSelf hPack hAppend⟩

end PPAC.Migration.ConstructionTowerHistoryClosure
