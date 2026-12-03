/- Pinned MonoidRounds.Round.cardinal_le / ContinuousTower.cardinal_le.
Actual SAME source recursive tower; INTERNAL ordinal induction on a pure
stage-size formula. Reuse existing full successor SizeBound and actual
canonical colimit Bound; object Choice explicit only for source union bound. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionTowerMapSucc

namespace PPAC.Migration.ConstructionTowerCardinality
ppac_model M in_universe u
open ForcingSupportSize (Small)
open ConstructionTowerHistory (Field Row)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Recursive Good)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u lengthBound Schedule history mu : M.Carrier .set}

def At (S mu i : M.Carrier .set) : Prop := ∀ N, Field 0 S i N → Small N mu

def AllSmall (J S mu : M.Carrier .set) : Prop := ∀ i,
  (Project.FirstOrderSemantics.reduct M).mem i J → At S mu i


/-- Reuse the already proved actual append size argument for initial,
complete-round successor and canonical limit rows. -/
theorem append_small {J S next S' output W G unitW markW HW CW L base : M.Carrier .set}
    (hFn : ForcingConditionGraphs.FunctionOn J S) (hSmall : AllSmall J S mu)
    (hPack : ConstructionRoundSelection.Pack W G unitW markW HW CW L base J output)
    (hWsize : Small W mu) (hAppend : ConstructionTowerAppend.Append J S output next S') :
    AllSmall next S' mu := by
  intro i _ A hA
  obtain ⟨A',m,v,a,V,T,L',f',time,⟨code,hCode,hRowPack⟩,he⟩ := hA
  change A = A' at he
  subst A'
  rcases (hAppend.2.2 i code).mp hCode with hOld | ⟨rfl,rfl⟩
  · have hiJ := ForcingConditionGraphs.function_input hFn hOld
    exact hSmall i hiJ A ⟨A,m,v,a,V,T,L',f',time,⟨code,hOld,hRowPack⟩,rfl⟩
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ConstructionRoundSelection.pack_injective hPack hRowPack
    exact hWsize

def atStage {m : Nat} (S mu i : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (ConstructionTowerHistory.field 0 S.succ i.succ (0 : Fin (m+1))) (ProjectSyntax.encode id
  (ForcingSupportSize.small (0 : Fin (m+1)) mu.succ))))

interpret_project_formula atStage {m} (S mu i) ↔ At
  closed_with [ProjectSyntax.freeClosed, ConstructionTowerHistory.field_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionTowerHistory.field_semantics hM 0, ForcingSupportSize.small_semantics (M := M)]


def allSmall {m : Nat} (J S mu : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (.mem (.bound (0 : Fin (m+1))) (.bound J.succ)) (atStage S.succ mu.succ (0 : Fin (m+1)))))

interpret_project_formula allSmall {m} (J S mu) ↔ AllSmall
  closed_with [atStage_freeClosed]
  interpreted_with [atStage_semantics hM]


theorem stage_small (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u lengthBound Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule lengthBound history)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hLengthSmall : Small lengthBound mu) : AllSmall lengthBound history mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let rawM := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have hLength := hCtx.2.2.2.2.2.2.2.2.2.1
  have hw := hCtx.1
  have hValid := ConstructionTowerIterationValidity.recursive_valid hM hCtx hRec (fun _ h => h)
  let property : M.Carrier .set → Prop := fun i => rawM.mem i lengthBound → At history mu i
  let schema : Project.UnarySchema 3 := {
    body := .imp (.mem (.bound 0) (.bound 1)) (atStage 2 3 0)
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,atStage_freeClosed] }
  let env : SetTheory.Env rawM 3 := {
    bound := Fin.cases lengthBound (Fin.cases history (Fin.cases mu Fin.elim0)), free := fun _ => zero }
  have he (i) : schema.denote env i ↔ property i := by
    simp only [Project.UnarySchema.denote,schema,Project.Formula.satisfies_imp_iff,
      Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,atStage_semantics hM]
    rfl
  intro i hi
  have hAll : property i := by
    apply (hLength.mem hi).induction property
    · obtain ⟨bad,hBad⟩ := ZF.separation_exists_d hZF schema.neg env i
      refine ⟨bad,fun index => (hBad index).trans (and_congr_right fun _ => ?_)⟩
      simp only [Project.UnarySchema.neg,Project.Formula.satisfies_neg_iff]
      exact not_congr (he index)
    · intro current hCurrent hPrevious hCurrentBound N hField
      obtain ⟨N0,m0,e0,a0,H0,C0,K0,f0,time,⟨code,hCode,hPack⟩,eqN⟩ := hField
      change N = N0 at eqN
      subst N0
      obtain ⟨prior,hRestrict,hOp⟩ := hRec.2 current hCurrentBound code hCode
      have hPriorRec := Structure.IsRecursiveSequence.restriction hRec hCurrentBound hRestrict
      have hPriorValid := ConstructionTowerIterationValidity.recursive_valid hM hCtx hPriorRec
        (hLength.transitive current hCurrentBound)
      have hGood : Good hM w Q R top D mul e mark H C lengthBound prior current :=
        ⟨hCurrent,hCurrentBound,hPriorValid⟩
      have hOldSmall (j L) (hj : rawM.mem j current) (hF : Field 0 prior j L) : Small L mu := by
        obtain ⟨A,m,e,a,H,C,K,f,t,⟨c,hc,hp⟩,eqL⟩ := hF
        have hGlobal : Row history j A m e a H C K f t :=
          ⟨c,((hRestrict.2 j c).mp hc).2,hp⟩
        exact hPrevious j hj (hLength.transitive current hCurrentBound j hj) L
          ⟨A,m,e,a,H,C,K,f,t,hGlobal,eqL⟩
      have hCase := (ConstructionTowerIteration.valid_step hM hCtx hGood hOp).1
      rcases hCase with ⟨_,hInit⟩ | ⟨_,prev,request,hSucc,_,hSuccValue⟩ | ⟨_,_,hLimitValue⟩
      · obtain ⟨_,identity,K,_,_,_,_,_,_,_,_,hInitialPack⟩ := hInit
        have eqD := (ConstructionRoundSelection.pack_injective hInitialPack hPack).1
        exact eqD ▸ hD
      · obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
          old,mOld,eOld,aOld,HOld,COld,K,f,next,_,_,_,hOldRow,_,
          raw,W,G,unitW,markW,HL,LC,O,base,roots,Out,identity,NewDomains,NewOut,
          hExt,hRaw,_,_,_,hNextPack⟩ := hSuccValue
        obtain ⟨_,W0,G0,unit0,mark0,HL0,LC0,O0,base0,roots0,Out0,hRaw0,hStep,_⟩ := hExt
        have hOld := hOldSmall prev old hSucc.predecessor_mem (ConstructionTowerValidity.row_field 0 hOldRow)
        have hW0 := hStep.1.2.2.2.2.2 mu hmu hOld
        have eqW := (ConstructionRoundSelection.pack_injective hRaw0 hRaw).1
        have eqN := (ConstructionRoundSelection.pack_injective hNextPack hPack).1
        exact (eqW.trans eqN) ▸ hW0
      · obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,_,_,
          L,G,unitL,markL,HL,LC,K,base,next,identity,NewDomains,NewOut,
          hResult,_,_,hLimitPack⟩ := hLimitValue
        obtain ⟨rep,projection,B,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hBound,_⟩ := hResult
        have hCurrentSmall : Small current mu := ForcingSupportSize.small_subset hM
          (hLength.transitive current hCurrentBound) hLengthSmall
        have hStages : ConstructionDirectedCardinality.StageSmall current Domains mu := by
          intro j A hj hAj
          have hField := (hCharts.1.2 j A).mp hAj
          exact hOldSmall j A hj hField.2
        have hL := hBound hChoice w mu hw hmu hCurrentSmall hStages
        have eqL := (ConstructionRoundSelection.pack_injective hLimitPack hPack).1
        exact eqL ▸ hL
  exact hAll hi


theorem exists_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u lengthBound Schedule)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hLength : Small lengthBound mu) :
    ∃ history Domains Muls Units Marks Heights Costs Incoming Origins Times E P F,
      Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule lengthBound history ∧
      ConstructionTowerValidity.Valid hM w Q R top D mul e mark H C lengthBound history ∧
      ConstructionTowerHistory.Charts lengthBound history Domains Muls Units Marks Heights Costs Incoming Origins Times ∧
      ForcingConditionGraphs.IdentityGraph lengthBound Times ∧
      ConstructionTowerTransitions.Order lengthBound E ∧
      ConstructionTowerTransitions.Matrix lengthBound history zero P F ∧
      ConstructionTowerDiagram.Data hM w Q R top D mul e mark H C lengthBound E Domains F Muls Units Marks Heights Costs Origins ∧
      (∀ i j, (Project.FirstOrderSemantics.reduct M).mem i lengthBound →
        (Project.FirstOrderSemantics.reduct M).mem j lengthBound →
        (Project.FirstOrderSemantics.reduct M).SuccessorOf j i →
        ConstructionTowerMapSucc.SuccessorAt hM w Q R top D mul e mark H C zero one Schedule history F i j) ∧
      AllSmall lengthBound history mu ∧ ConstructionDirectedCardinality.StageSmall lengthBound Domains mu := by
  obtain ⟨history,Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
    hRec,hValid,hCharts,hTime,hE,hF,hData,hSucc⟩ := ConstructionTowerMapSucc.exists_tower hM hOrder hCtx
  have hSmall := stage_small hM hChoice hCtx hRec hmu hD hLength
  have hStages : ConstructionDirectedCardinality.StageSmall lengthBound Domains mu := by
    intro i N hi hN
    exact hSmall i hi N ((hCharts.1.2 i N).mp hN).2
  exact ⟨history,Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
    hRec,hValid,hCharts,hTime,hE,hF,hData,hSucc,hSmall,hStages⟩

end PPAC.Migration.ConstructionTowerCardinality
