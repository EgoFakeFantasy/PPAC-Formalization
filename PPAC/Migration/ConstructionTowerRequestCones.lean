/- Pinned CompleteRounds.probe_independent / creates_merger on the ACTUAL tower.
Read map_succ, the saved later incoming leg, and actual fromBase naturality.
Return both original request conclusions at every later internal cut. -/
import PPAC.Migration.ConstructionConeTransport
import PPAC.Migration.ConstructionTowerMapSucc

namespace PPAC.Migration.ConstructionTowerRequestCones
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid row_field)
open ConstructionTowerTransitions (Before Matrix)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Recursive)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionRequestSchedule (ProbeCode MergerCode)
open ForcingSupportSize (MapsTo)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 8192

def At (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one Schedule history F i j k : M.Carrier .set) : Prop :=
  ∃ raw request N mulN eN markN HN CN K f W G unitW markW HL LC NewOut base O roots
      V GV unitV markV HV CV KV baseV leg,
    PureKuratowski.PairMember M i request Schedule ∧
    Row history i N mulN eN markN HN CN K f i ∧
    Row history j W G unitW markW HL LC NewOut base j ∧
    Row history k V GV unitV markV HV CV KV baseV k ∧
    ConstructionRoundSelection.Picked hM w Q R top zero one D mul e mark H C
      N mulN eN markN HN CN f request raw ∧
    ConstructionRoundSelection.Pack W G unitW markW HL LC O base roots raw ∧
    ConstructionRoundStep.Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f
      W G unitW markW HL LC O base ∧
    ConstructionRoundSelection.Done w D mul zero one request W G markW O base roots ∧
    Product F i j O ∧
    ConstructionRoundSource.Provenance hM w zero one request N mulN eN markN f W G unitW O roots ∧
    Product F j k leg ∧
    (∀ a b node, ProbeCode zero a b node request →
      ∃ ON genV, ConstructionRoundFields.MapFields hM w Q N V mulN GV eN unitV markN markV HN CN HV CV ON ∧
        NodeMap O leg ON ∧ Product F i k ON ∧ PureKuratowski.PairMember M roots genV leg ∧
        ConstructionProbeIndependent.Realized N mulN markN f V GV ON genV a b node ∧
        ConstructionRoundFresh.ProbeWitness w V GV markV baseV a b node genV ∧
        ∀ x, ¬ PureKuratowski.PairMember M x genV ON) ∧
    (∀ n P, MergerCode one n P request →
      ∃ rootsV, MapsTo n V rootsV ∧ NodeMap roots leg rootsV ∧
        ConstructionMergerRootSystem.RootSystem n P V GV baseV rootsV)

/-- No supplied cut leg, conservative law, image graph or fromBase equation.
They are read from the same valid recursive tower, including the cut j itself. -/
theorem at_later (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one u J Schedule history P F i j k : M.Carrier .set}
    (hCtx : Context hM w Q R top D mul e mark H C zero one u J Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one J Schedule J history)
    (hF : Matrix J history zero P F)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hk : (Project.FirstOrderSemantics.reduct M).mem k J)
    (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf j i) (hBefore : Before j k) :
    At hM w Q R top D mul e mark H C zero one Schedule history F i j k := by
  have hV := ConstructionTowerIterationValidity.recursive_valid hM hCtx hRec (fun _ h => h)
  obtain ⟨raw,request,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,roots,
    hRequest,hRowI,hRowJ,hPicked,hRaw,hStep,hDone,hO,hSource⟩ :=
    ConstructionTowerMapSucc.map_succ_selected hM hCtx hRec hF hi hj hSucc
  obtain ⟨V,GV,unitV,markV,HV,CV,KV,baseV,hRowK⟩ := hV.1.2 k hk
  obtain ⟨leg,hLeg⟩ := ConstructionTowerTransitions.leg_total (i := j) hV.1
    (ConstructionTowerValidity.incoming_rows hM hV) hk
  have hGlobal : Product F j k leg := (hF.2.2 j k leg).mpr ⟨hj,hk,hLeg⟩
  have hLegEdge := (ConstructionTowerTransitions.matrix_at hV.1 hF hj hk hBefore (row_field 6 hRowK)).mp hGlobal
  have hLegData := hV.2.2.1 j k W G unitW markW HL LC NewOut base V GV unitV markV HV CV KV baseV leg
    hj hk hBefore hRowJ hRowK hLegEdge
  have hLegMap := hLegData.1
  have hNatural := hV.2.2.2.2 j k base baseV KV leg hj hk hBefore
    (row_field 7 hRowJ) (row_field 7 hRowK) (row_field 6 hRowK) hLegEdge
  have hStageI := hV.2.1 i hi N mulN eN markN HN CN K f hRowI
  have hStageK := hV.2.1 k hk V GV unitV markV HV CV KV baseV hRowK
  obtain ⟨hw,_,_,_,hone,_,_,hz,hzw,hLength,_,hRequests⟩ := hCtx
  have hne := ConstructionRequestSchedule.zero_ne_one hz hone
  have hObjN := hStageI.1
  have hOrigin : MapsTo D N f := hStageI.2.1.1.1.1
  have hOMap : MapsTo N W O := hStep.1.2.1.1.1.1
  have hBeforeIK : Before i k := by
    rcases hBefore with hjk | he
    · exact Or.inl ((hLength.mem hk).transitive j hjk i hSucc.predecessor_mem)
    · subst k
      exact Or.inl hSucc.predecessor_mem
  obtain ⟨global,hGlobalLeg⟩ := ConstructionTowerTransitions.leg_total (i := i) hV.1
    (ConstructionTowerValidity.incoming_rows hM hV) hk
  have hGlobalIK : Product F i k global := (hF.2.2 i k global).mpr ⟨hi,hk,hGlobalLeg⟩
  have hGlobalEdge := (ConstructionTowerTransitions.matrix_at hV.1 hF hi hk hBeforeIK (row_field 6 hRowK)).mp hGlobalIK
  have hOldEdge := (ConstructionTowerTransitions.matrix_at hV.1 hF hi hj (Or.inl hSucc.predecessor_mem) (row_field 6 hRowJ)).mp hO
  have hCompGlobal := hV.2.2.2.1 i j k NewOut KV O leg global hi hj hk
    (Or.inl hSucc.predecessor_mem) hBefore (row_field 6 hRowJ) (row_field 6 hRowK) hOldEdge hLegEdge hGlobalEdge
  have hGlobalMap := (hV.2.2.1 i k N mulN eN markN HN CN K f V GV unitV markV HV CV KV baseV global
    hi hk hBeforeIK hRowI hRowK hGlobalEdge).1
  refine ⟨raw,request,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,roots,
    V,GV,unitV,markV,HV,CV,KV,baseV,leg,
    hRequest,hRowI,hRowJ,hRowK,hPicked,hRaw,hStep,hDone,hO,hSource,hGlobal,?_,?_⟩
  · intro a b node hCode
    obtain ⟨ON,genV,hON,hOC,hGenV,hRealized⟩ :=
      ConstructionConeTransport.probe_after hM hw hz hzw hObjN.1 hObjN.2.1 hObjN.2.2.2.1
        hne hCode hSource hOMap hLegMap.1
    have eqON := ConstructionRequestMaps.node_map_unique hM hON hGlobalMap.1.1.1 hOC hCompGlobal
    subst ON
    obtain ⟨hWitness,hFresh⟩ := ConstructionRoundFresh.probe_of_completed hne hCode hDone
    obtain ⟨oa,ob,mapped,ha,hb,hNode,hProfile⟩ := hWitness
    obtain ⟨mappedV,oaV,obV,markV',genV',hMapped,haV,hbV,hmV,hgV,hProfileV⟩ :=
      hLegData.2 oa ob markW roots mapped hProfile
    have eqMark := ForcingConditionGraphs.function_unique hLegMap.1.1.1.1 hmV hLegMap.2.2.2.1
    have eqGen := ForcingConditionGraphs.function_unique hLegMap.1.1.1.1 hgV hGenV
    subst markV'; subst genV'
    refine ⟨global,genV,hGlobalMap,hOC,hGlobalIK,hGenV,hRealized,?_,?_⟩
    · exact ⟨oaV,obV,mappedV,(hNatural a oaV).mpr ⟨oa,ha,haV⟩,
        (hNatural b obV).mpr ⟨ob,hb,hbV⟩,
        ConstructionRoundFields.node_comp hNatural hNode hMapped,hProfileV⟩
    · intro x hx
      obtain ⟨old,hOld,hImage⟩ := (hOC x genV).mp hx
      have he := hLegMap.1.1.2 old roots genV hImage hGenV
      exact hFresh x (he ▸ hOld)
  · intro n P hCode
    obtain ⟨hMerger,_⟩ := ConstructionRoundFresh.merger_of_completed hne hCode hDone
    have hPrescription : ConstructionMergerRelations.Prescription n D P := by
      rcases hRequests i request hRequest with ⟨a,b,node,hProbe,_⟩ | ⟨n',P',hCode',_,_,hP,_⟩
      · exact False.elim (ConstructionRequestSchedule.code_disjoint hne hProbe hCode)
      · obtain ⟨en,ep⟩ := ConstructionRequestSchedule.merger_code_injective hCode hCode'
        subst n'; subst P'
        exact hP
    obtain ⟨ON,baseV',rootsV,hON,hBase',hRootsV,hOC,hRC,hBC,hFinal⟩ :=
      ConstructionConeTransport.merger_after hM hw hz hzw hObjN.1 hStep.1.1.1 hne hCode hSource
        hPrescription hOrigin hOMap hMerger.1 hLegMap.1 hLegMap.2.1
    have hActual : NodeMap f ON baseV := ConstructionRoundFields.node_comp hOC hStep.2.1 hNatural
    have eqBase := ConstructionRequestMaps.node_map_unique hM hBase' hStageK.2.1.1.1.1 hBC hActual
    subst baseV'
    exact ⟨rootsV,hRootsV,hRC,hFinal⟩

end PPAC.Migration.ConstructionTowerRequestCones
