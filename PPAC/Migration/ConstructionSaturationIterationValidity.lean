/- Pinned CompleteRounds.Saturation.tower / preservesProfiles / cardinal_le.
Prove the actual native recursive outer history fully Valid AND AllSmall.
Reuse the existing native internal ordinal induction, explicit pure bad-set
Separation, restriction/locality and full weighted diagram extraction.
No given valid recursive tower, external standard indices or host WF. -/
import PPAC.Migration.ModelFormulaContract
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

interpret_project_formula correct {m} (w Q R top D mul e mark H C zero one K mu lengthBound length) ↔ Correct hM
  closed_with [ConstructionSaturationIteration.recursive_freeClosed, ConstructionTowerValidity.valid_freeClosed,
    ConstructionTowerCardinality.allSmall_freeClosed]
  interpreted_with [ConstructionSaturationIteration.recursive_semantics hM,
    ConstructionTowerValidity.valid_semantics hM, ConstructionTowerCardinality.allSmall_semantics hM]


theorem recursive_valid_small (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound length history)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset length lengthBound) :
    Valid hM w Q R top D mul e mark H C length history ∧ AllSmall length history mu := by
  let rawM := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have hZF := ModelTransfer.project_models_iff.mp hM
  let property : M.Carrier .set → Prop := Correct hM w Q R top D mul e mark H C zero one K mu lengthBound
  let schema : Project.UnarySchema 15 := {
    body := correct 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0
    freeClosed := correct_freeClosed .. }
  let env := ConstructionSaturationIteration.operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound
  have he (index) : schema.denote env index ↔ property index :=
    correct_semantics hM (env.push index) 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0
  have hAll : property length := by
    apply hRec.1.1.induction property
    · obtain ⟨bad,hBad⟩ := ZF.separation_exists_d hZF schema.neg env length
      refine ⟨bad,fun index => (hBad index).trans (and_congr_right fun _ => ?_)⟩
      simp only [Project.UnarySchema.neg,Project.Formula.satisfies_neg_iff]
      exact not_congr (he index)
    · intro current hCurrent hPrevious seq hSequence hSubset
      have hFn := ConstructionTowerIterationValidity.function_of_sequence hM hSequence.1
      have hCover : ∀ i, rawM.mem i current →
          ∃ next segment, rawM.SuccessorOf next i ∧
            Valid hM w Q R top D mul e mark H C next segment ∧ AllSmall next segment mu ∧
            rawM.IsRestrictionOf I segment seq next := by
        intro i hi
        obtain ⟨value,hv,_⟩ := hFn.2 i hi
        obtain ⟨prior,hRestriction,hOp⟩ := hSequence.2 i hi value hv
        have hPriorRec := Structure.IsRecursiveSequence.restriction hSequence hi hRestriction
        have hPriorSub : rawM.MemberSubset i lengthBound :=
          fun x hx => hSubset x (hCurrent.transitive i hi x hx)
        have hPrior := hPrevious i hi prior hPriorRec hPriorSub
        have hGood : Good hM w Q R top D mul e mark H C mu lengthBound prior i :=
          ⟨hCurrent.mem hi,hSubset i hi,hPrior.1,hPrior.2⟩
        obtain ⟨next,segment,hAppend,hValid,hSmall⟩ :=
          (ConstructionSaturationIteration.valid_step hM hOrder hChoice hCtx hGood hOp).2
        have hSucc := hAppend.1
        have hGraph := hAppend.2.2
        have hPrefixRel : rawM.IsSetRelation I segment := by
          intro p hp
          obtain ⟨x,y,_,hc⟩ := hValid.1.1.1 p hp
          exact ⟨x,y,hc⟩
        have hPrefixRestriction : rawM.IsRestrictionOf I segment seq next := by
          refine ⟨hPrefixRel,fun j v => ?_⟩
          constructor
          · intro hjv
            rcases (hGraph j v).mp hjv with hjv | ⟨rfl,rfl⟩
            · obtain ⟨hj,hv0⟩ := (hRestriction.2 j v).mp hjv
              exact ⟨(hSucc j).mpr (Or.inl hj),hv0⟩
            · exact ⟨hSucc.predecessor_mem,hv⟩
          · rintro ⟨hj,hjv⟩
            apply (hGraph j v).mpr
            rcases (hSucc j).mp hj with hj | he
            · exact Or.inl ((hRestriction.2 j v).mpr ⟨hj,hjv⟩)
            · have ej := (ModelTransfer.extensionality hM).eq_of_same_members j i he
              subst j
              exact Or.inr ⟨rfl,ForcingConditionGraphs.function_unique hFn hjv hv⟩
        exact ⟨next,segment,hSucc,hValid,hSmall,hPrefixRestriction⟩
      refine ⟨ConstructionTowerIterationValidity.valid_of_cover hM hCurrent hFn (fun i hi => ?_),?_⟩
      · obtain ⟨next,segment,hs,hV,_,hr⟩ := hCover i hi
        exact ⟨next,segment,hs,hV,hr⟩
      · intro i hi N hN
        obtain ⟨next,segment,hs,_,hSmall,hr⟩ := hCover i hi
        obtain ⟨A,m,v,a,U,V,L,f,time,⟨code,hCode,hPack⟩,he⟩ := hN
        have hSegmentRow : Row segment i A m v a U V L f time :=
          ⟨code,(hr.2 i code).mpr ⟨hs.predecessor_mem,hCode⟩,hPack⟩
        exact hSmall i hs.predecessor_mem N ⟨A,m,v,a,U,V,L,f,time,hSegmentRow,he⟩
  exact hAll history hRec hSub

theorem exists_valid (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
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

theorem map_succ_selected (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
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
theorem exists_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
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
