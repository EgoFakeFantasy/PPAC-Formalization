/- Pinned CompleteRounds.Saturation.tower / preservesProfiles / cardinal_le.
Prove the actual native recursive outer history fully Valid AND AllSmall.
Reuse the existing native internal ordinal induction, explicit pure bad-set
Separation, restriction/locality and full weighted diagram extraction.
No given valid recursive tower, external standard indices or host WF. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionSaturationIteration

namespace PPAC.Migration.ConstructionSaturationIterationValidity
ppac_model M in_universe u
open ConstructionSaturationIterationCases (Context)
open ConstructionSaturationIteration (Good Operation Recursive)
open ConstructionTowerHistory (Row Field)
open ConstructionTowerValidity (Valid row_field)
open ConstructionTowerCardinality (AllSmall)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u K mu lengthBound length history : M.Carrier .set}

def Correct (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu lengthBound length : M.Carrier .set) : Prop :=
  ∀ history, Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound length history →
    (Project.FirstOrderSemantics.reduct M).MemberSubset length lengthBound →
      Valid hM w Q R top D mul e mark H C length history ∧ AllSmall length history mu

def correct {m : Nat} (w Q R top D mul e mark H C zero one K mu lengthBound length : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (ConstructionSaturationIteration.recursive w.succ Q.succ R.succ top.succ D.succ mul.succ
  e.succ mark.succ H.succ C.succ zero.succ one.succ K.succ mu.succ lengthBound.succ length.succ (0 : Fin
  (m+1))) (.imp (.forallE (.imp (.mem (.bound (0 : Fin (m+2))) (.bound length.succ.succ)) (.mem (.bound (0 :
  Fin (m+2))) (.bound lengthBound.succ.succ)))) (.conj (ConstructionTowerValidity.valid w.succ Q.succ R.succ
  top.succ D.succ mul.succ e.succ mark.succ H.succ C.succ length.succ (0 : Fin (m+1)))
  (ConstructionTowerCardinality.allSmall length.succ (0 : Fin (m+1)) mu.succ)))))

infer_project_contract correct {m} (w Q R top D mul e mark H C zero one K mu lengthBound length) ↔ Correct hM


model_theorem recursive_valid_small ⟪orderedModelWithDirectedChoice⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound length history)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset length lengthBound) :
    Valid hM w Q R top D mul e mark H C length history ∧ AllSmall length history mu := by
  let property : M.Carrier .set → Prop := Correct hM w Q R top D mul e mark H C zero one K mu lengthBound
  let schema : Project.UnarySchema 15 := {
    body := correct 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0
    freeClosed := correct_freeClosed .. }
  let env := ConstructionSaturationIteration.operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound
  have he (index) : schema.denote env index ↔ property index :=
    correct_semantics hM (env.push index) 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0
  refine ConstructionTowerIterationValidity.recursive_cover_induction hM schema env
    (invariant := fun i s => Valid hM w Q R top D mul e mark H C i s ∧ AllSmall i s mu) he
    (fun hOrd hi hPrior hop =>
      (ConstructionSaturationIteration.valid_step hM hOrder hChoice hCtx ⟨hOrd,hi,hPrior.1,hPrior.2⟩ hop).2)
    (fun hOrd hFn hCover => ?_) hRec hSub
  refine ⟨ConstructionTowerIterationValidity.valid_of_cover hM hOrd hFn (fun i hi => ?_),?_⟩
  · obtain ⟨next,segment,hs,hV,hr⟩ := hCover i hi
    exact ⟨next,segment,hs,hV.1,hr⟩
  · intro i hi N hN
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover i hi
    exact hV.2 i hs.predecessor_mem N
      ((ConstructionTowerIterationValidity.field_restriction_iff hM 0 hr hs.predecessor_mem).mpr hN)

model_theorem exists_valid ⟪orderedModelWithDirectedChoice⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound) :
    ∃ history, Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound lengthBound history ∧
      Valid hM w Q R top D mul e mark H C lengthBound history ∧ AllSmall lengthBound history mu := by
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLength,_⟩ := hCtxCopy
  obtain ⟨history,hRec⟩ := ConstructionSaturationIteration.recursive_exists hM hOrder hChoice hCtx hLength
  exact ⟨history,hRec,recursive_valid_small hM hOrder hChoice hCtx hRec (fun _ h => h)⟩


/-- The exact global transition is the inclusion of the SAME trace-bearing
selected complete round; preserve its raw tuple and current/base equations. -/
def SelectedAt (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one K mu history F i j raw : M.Carrier .set) : Prop :=
  ∃ Requests N mulN eN markN HN CN L f W G unitW markW HW CW NewOut baseW O,
    Row history i N mulN eN markN HN CN L f i ∧
    Row history j W G unitW markW HW CW NewOut baseW j ∧
    ConstructionSaturationStep.Picked hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    ConstructionSaturationStep.Candidate hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    ConstructionRoundSelection.Pack W G unitW markW HW CW O Requests zero raw ∧
    ForcingDiagramOrder.Product F i j O ∧ ConstructionProbeMappedPath.NodeMap f O baseW

model_theorem map_succ_selected ⟪orderedModelWithDirectedChoice⟫
    {P F i j : M.Carrier .set}
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound lengthBound history)
    (hF : ConstructionTowerTransitions.Matrix lengthBound history zero P F)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i lengthBound)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j lengthBound)
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf j i) :
    ∃ raw, SelectedAt hM w Q R top zero one K mu history F i j raw := by
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,hz,_,_,_,_,_,_,hLength,_⟩ := hCtxCopy
  have hValid := (recursive_valid_small hM hOrder hChoice hCtx hRec (fun _ h => h)).1
  obtain ⟨code,hCode,_⟩ := hValid.1.1.2 j hj
  obtain ⟨prior,hRestrict,hOp⟩ := hRec.2 j hj code hCode
  have hPriorRec := Structure.IsRecursiveSequence.restriction hRec hj hRestrict
  have hPriorSub : (Project.FirstOrderSemantics.reduct M).MemberSubset j lengthBound :=
    hLength.transitive j hj
  have hPrior := recursive_valid_small hM hOrder hChoice hCtx hPriorRec hPriorSub
  have hGood : Good hM w Q R top D mul e mark H C mu lengthBound prior j :=
    ⟨hLength.mem hj,hj,hPrior.1,hPrior.2⟩
  have hCase := (ConstructionSaturationIteration.valid_step hM hOrder hChoice hCtx hGood hOp).1
  rcases hCase with ⟨he,_⟩ | ⟨_,prev,hSucc,hValue⟩ | ⟨_,hNo,_⟩
  · exact False.elim (hz i (he ▸ hs.predecessor_mem))
  · have eqPrev := ConstructionTowerIterationCases.predecessor_unique hM (hLength.mem hj) hSucc hs
    subst prev
    obtain ⟨Domains,N,mulN,eN,markN,HN,CN,L,f,next,raw,Requests,W,G,unitW,markW,HW,CW,O,Out,baseW,
      identity,NewDomains,NewOut,hChart,hRow,_,hNext,hPicked,hCandidate,hRaw,hGraph,hOut,hSuccEq,
      hBaseGraph,hMap,hSelf,hPack⟩ := hValue
    have hRowGlobal : Row history i N mulN eN markN HN CN L f i := by
      obtain ⟨c,hc,hp⟩ := hRow
      exact ⟨c,((hRestrict.2 i c).mp hc).2,hp⟩
    have hTarget : Row history j W G unitW markW HW CW NewOut baseW j := ⟨code,hCode,hPack⟩
    obtain ⟨_,_,_,next0,id0,_,_,hId0,hIdentity0⟩ :=
      hPrior.1.2.1 i hs.predecessor_mem N mulN eN markN HN CN L f hRow
    obtain ⟨leg,hLeg,_⟩ := hOut.1.2 i hs.predecessor_mem
    have eqLeg := hSuccEq i id0 leg hs.predecessor_mem hId0 hIdentity0 hLeg
    have hOldO : PureKuratowski.PairMember M i O Out := eqLeg ▸ hLeg
    obtain ⟨_,_,_,_,_,hNewGraph,_⟩ := hSelf
    have hNewO : PureKuratowski.PairMember M i O NewOut := (hNewGraph i O).mpr (Or.inl hOldO)
    have hGlobalO : ForcingDiagramOrder.Product F i j O :=
      (ConstructionTowerTransitions.matrix_at hValid.1 hF hi hj
        (Or.inl hs.predecessor_mem) (row_field 6 hTarget)).mpr hNewO
    exact ⟨raw,Requests,N,mulN,eN,markN,HN,CN,L,f,W,G,unitW,markW,HW,CW,NewOut,baseW,O,
      hRowGlobal,hTarget,hPicked,hCandidate,hRaw,hGlobalO,hBaseGraph⟩
  · exact False.elim (hNo ⟨i,hs⟩)

/-- Actual multi-round recursive tower with the SAME original full weighted
diagram, all base maps/naturality, identity time and all internal stage bounds. -/
model_theorem exists_tower ⟪orderedModelWithDirectedChoice⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound) :
    ∃ history Domains Muls Units Marks Heights Costs Incoming Origins Times E P F,
      Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound lengthBound history ∧
      Valid hM w Q R top D mul e mark H C lengthBound history ∧ AllSmall lengthBound history mu ∧
      ConstructionTowerHistory.Charts lengthBound history Domains Muls Units Marks Heights Costs Incoming Origins Times ∧
      ForcingConditionGraphs.IdentityGraph lengthBound Times ∧
      ConstructionTowerTransitions.Order lengthBound E ∧
      ConstructionTowerTransitions.Matrix lengthBound history zero P F ∧
      ConstructionTowerDiagram.Data hM w Q R top D mul e mark H C lengthBound E Domains F Muls Units Marks Heights Costs Origins ∧
      (∀ i j, (Project.FirstOrderSemantics.reduct M).mem i lengthBound →
        (Project.FirstOrderSemantics.reduct M).mem j lengthBound →
        (Project.FirstOrderSemantics.reduct M).SuccessorOf j i →
        ∃ raw, SelectedAt hM w Q R top zero one K mu history F i j raw) := by
  obtain ⟨history,hRec,hValid,hSmall⟩ := exists_valid hM hOrder hChoice hCtx
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLength,_⟩ := hCtxCopy
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,hData⟩ :=
    ConstructionTowerDiagram.exists_data hM zero hLength hValid
  have hCopy := hCharts
  obtain ⟨_,_,_,_,_,_,_,_,cT⟩ := hCharts
  exact ⟨history,Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
    hRec,hValid,hSmall,hCopy,ConstructionTowerHistory.time_identity hValid.1 cT,hE,hF,hData,
      fun i j hi hj hs => map_succ_selected hM hOrder hChoice hCtx hRec hF hi hj hs⟩



end PPAC.Migration.ConstructionSaturationIterationValidity
