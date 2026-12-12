/- Pinned ConstructionIteration / Round.underFunctor: prove the ACTUAL
recursive history fully valid, using INTERNAL ordinal induction with the
explicit pure counterexample formula. No Type-level well-foundedness,
external standard length, or supplied valid recursive history. -/
import PPAC.Migration.ConstructionTowerIteration

namespace PPAC.Migration.ConstructionTowerIterationValidity
ppac_model M in_universe u
open ConstructionTowerHistory (Row Records Field)
open ConstructionTowerValidity (Valid)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Good Operation Recursive)
open ForcingConditionGraphs (FunctionOn)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u lengthBound Schedule length history : M.Carrier .set}

theorem function_of_sequence (hM : FirstOrder.Theory.Models M nativeZF)
    {S J : M.Carrier .set}
    (hSeq : (Project.FirstOrderSemantics.reduct M).IsSequenceOfLength
      (KuratowskiZF.interpretation hM) S J) : FunctionOn J S := by
  constructor
  · intro row hrow
    obtain ⟨x,y,hc⟩ := hSeq.2.1.1 row hrow
    exact ⟨x,y,(hSeq.2.2 x).mpr ⟨y,row,hc,hrow⟩,hc⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (hSeq.2.2 x).mp hx
    exact ⟨y,hy,fun z hz => hSeq.2.1.2 x z y hz hy⟩

theorem row_restriction_iff (hM : FirstOrder.Theory.Models M nativeZF) {next segment i A m v a U V K f time}
    (hr : (Project.FirstOrderSemantics.reduct M).IsRestrictionOf
      (KuratowskiZF.interpretation hM) segment history next)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i next) :
    Row segment i A m v a U V K f time ↔ Row history i A m v a U V K f time := by
  constructor
  · rintro ⟨code,hc,hp⟩
    exact ⟨code,((hr.2 i code).mp hc).2,hp⟩
  · rintro ⟨code,hc,hp⟩
    exact ⟨code,(hr.2 i code).mpr ⟨hi,hc⟩,hp⟩

theorem field_restriction_iff (hM : FirstOrder.Theory.Models M nativeZF) {next segment i value} (k : Fin 9)
    (hr : (Project.FirstOrderSemantics.reduct M).IsRestrictionOf
      (KuratowskiZF.interpretation hM) segment history next)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i next) :
    Field k segment i value ↔ Field k history i value := by
  constructor
  · rintro ⟨A,m,v,a,U,V,K,f,time,hRow,he⟩
    exact ⟨A,m,v,a,U,V,K,f,time,(row_restriction_iff hM hr hi).mp hRow,he⟩
  · rintro ⟨A,m,v,a,U,V,K,f,time,hRow,he⟩
    exact ⟨A,m,v,a,U,V,K,f,time,(row_restriction_iff hM hr hi).mpr hRow,he⟩

/-- Full validity is local to ONE valid initial segment containing the
largest mentioned index. This is a history-locality proof, not a new
algebraic colimit construction. -/
theorem valid_of_cover (hM : FirstOrder.Theory.Models M nativeZF)
    (hLength : (Project.FirstOrderSemantics.reduct M).IsOrdinal length)
    (hFn : FunctionOn length history)
    (hCover : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i length →
      ∃ next segment, (Project.FirstOrderSemantics.reduct M).SuccessorOf next i ∧
        Valid hM w Q R top D mul e mark H C next segment ∧
        (Project.FirstOrderSemantics.reduct M).IsRestrictionOf
          (KuratowskiZF.interpretation hM) segment history next) :
    Valid hM w Q R top D mul e mark H C length history := by
  have before_mem {next i j}
      (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf next j)
      (hij : ConstructionTowerTransitions.Before i j) :
      (Project.FirstOrderSemantics.reduct M).mem i next := by
    apply (hs i).mpr
    rcases hij with hi | he
    · exact Or.inl hi
    · subst i
      exact Or.inr fun _ => Iff.rfl
  refine ⟨⟨hFn,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover i hi
    obtain ⟨A,m,v,a,U,V,K,f,hRow⟩ := hV.1.2 i hs.predecessor_mem
    exact ⟨A,m,v,a,U,V,K,f,(row_restriction_iff hM hr hs.predecessor_mem).mp hRow⟩
  · intro i hi A m v a U V K f hRow
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover i hi
    exact hV.2.1 i hs.predecessor_mem A m v a U V K f
      ((row_restriction_iff hM hr hs.predecessor_mem).mpr hRow)
  · intro i j A m v a U V K f B n z b X Y L g t _ hj bij ri rj ht
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover j hj
    have hi' := before_mem hs bij
    exact hV.2.2.1 i j A m v a U V K f B n z b X Y L g t
      hi' hs.predecessor_mem bij ((row_restriction_iff hM hr hi').mpr ri)
      ((row_restriction_iff hM hr hs.predecessor_mem).mpr rj) ht
  · intro i j k L K f g h hi hj hk bij bjk hL hK hf hg hh
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover k hk
    have bik : ConstructionTowerTransitions.Before i k := by
      rcases bij with hij | he
      · rcases bjk with hjk | he'
        · exact Or.inl (hLength.wellOrder.linear.trans i hi j hj k hk hij hjk)
        · subst k
          exact Or.inl hij
      · subst j
        exact bjk
    have hi' := before_mem hs bik
    have hj' := before_mem hs bjk
    exact hV.2.2.2.1 i j k L K f g h hi' hj' hs.predecessor_mem bij bjk
      ((field_restriction_iff hM 6 hr hj').mpr hL) ((field_restriction_iff hM 6 hr hs.predecessor_mem).mpr hK) hf hg hh
  · intro i j f g K t _ hj bij hf hg hK ht
    obtain ⟨next,segment,hs,hV,hr⟩ := hCover j hj
    have hi' := before_mem hs bij
    exact hV.2.2.2.2 i j f g K t hi' hs.predecessor_mem bij
      ((field_restriction_iff hM 7 hr hi').mpr hf) ((field_restriction_iff hM 7 hr hs.predecessor_mem).mpr hg)
      ((field_restriction_iff hM 6 hr hs.predecessor_mem).mpr hK) ht

def Correct (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one lengthBound Schedule length : M.Carrier .set) : Prop :=
  ∀ history, Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule length history →
    (Project.FirstOrderSemantics.reduct M).MemberSubset length lengthBound →
      Valid hM w Q R top D mul e mark H C length history


def correct {m : Nat} (w Q R top D mul e mark H C zero one lengthBound Schedule length : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (ConstructionTowerIteration.recursive w.succ Q.succ R.succ top.succ D.succ mul.succ e.succ
  mark.succ H.succ C.succ zero.succ one.succ lengthBound.succ Schedule.succ length.succ (0 : Fin (m+1)))
  (.imp (.forallE (.imp (.mem (.bound (0 : Fin (m+2))) (.bound length.succ.succ)) (.mem (.bound (0 : Fin
  (m+2))) (.bound lengthBound.succ.succ)))) (ConstructionTowerValidity.valid w.succ Q.succ R.succ top.succ
  D.succ mul.succ e.succ mark.succ H.succ C.succ length.succ (0 : Fin (m+1))))))

interpret_project_formula correct {m} (w Q R top D mul e mark H C zero one lengthBound Schedule length) ↔ Correct hM
  closed_with [ConstructionTowerIteration.recursive_freeClosed, ConstructionTowerValidity.valid_freeClosed]
  interpreted_with [ConstructionTowerIteration.recursive_semantics hM, ConstructionTowerValidity.valid_semantics hM]


/-- The counterexample set for ordinal induction is defined by the negation of
the supplied internal unary schema. -/
theorem schema_ordinal_induction (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (schema : Project.UnarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    {property : M.Carrier .set → Prop} (read : ∀ i, schema.denote env i ↔ property i)
    {last : M.Carrier .set} (ordinal : (Project.FirstOrderSemantics.reduct M).IsOrdinal last)
    (step : ∀ i, (Project.FirstOrderSemantics.reduct M).IsOrdinal i →
      (∀ j, (Project.FirstOrderSemantics.reduct M).mem j i → property j) → property i) : property last := by
  refine ordinal.induction property ?_ step
  refine ExactSeparation.restrict (ModelTransfer.project_models_iff.mp hM) schema.neg env last (fun i => ?_)
  simp only [Project.UnarySchema.denote, Project.UnarySchema.neg, Project.Formula.satisfies_neg_iff]
  exact not_congr (read i)

/-- At each index, restrict the internal sequence, take its actual operator
value, and append it back. The successor segments cover the sequence; the
caller supplies the local invariant and its gluing law. -/
theorem recursive_cover_induction (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (schema : Project.UnarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    {op invariant : M.Carrier .set → M.Carrier .set → Prop} {bound length history : M.Carrier .set}
    (read : ∀ i, schema.denote env i ↔ ∀ seq,
      (Project.FirstOrderSemantics.reduct M).IsRecursiveSequence (KuratowskiZF.interpretation hM) op seq i →
      (Project.FirstOrderSemantics.reduct M).MemberSubset i bound → invariant i seq)
    (step : ∀ {i prior value}, (Project.FirstOrderSemantics.reduct M).IsOrdinal i →
      (Project.FirstOrderSemantics.reduct M).mem i bound → invariant i prior → op prior value →
      ∃ next segment, ConstructionTowerAppend.Append i prior value next segment ∧ invariant next segment)
    (glue : ∀ {i seq}, (Project.FirstOrderSemantics.reduct M).IsOrdinal i → FunctionOn i seq →
      (∀ j, (Project.FirstOrderSemantics.reduct M).mem j i → ∃ next segment,
        (Project.FirstOrderSemantics.reduct M).SuccessorOf next j ∧ invariant next segment ∧
        (Project.FirstOrderSemantics.reduct M).IsRestrictionOf (KuratowskiZF.interpretation hM) segment seq next) →
      invariant i seq)
    (hRec : (Project.FirstOrderSemantics.reduct M).IsRecursiveSequence (KuratowskiZF.interpretation hM) op history length)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset length bound) : invariant length history := by
  let rawM := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  refine schema_ordinal_induction hM schema env read hRec.1.1 ?_ history hRec hSub
  intro current hCurrent hPrevious seq hSequence hSubset
  have hFn := function_of_sequence hM hSequence.1
  apply glue hCurrent hFn
  intro i hi
  obtain ⟨value,hv,_⟩ := hFn.2 i hi
  obtain ⟨prior,hRestriction,hOp⟩ := hSequence.2 i hi value hv
  have hPrior := hPrevious i hi prior (Structure.IsRecursiveSequence.restriction hSequence hi hRestriction)
    (fun x hx => hSubset x (hCurrent.transitive i hi x hx))
  obtain ⟨next,segment,hAppend,hInvariant⟩ := step (hCurrent.mem hi) (hSubset i hi) hPrior hOp
  have hSucc := hAppend.1
  have hGraph := hAppend.2.2
  have hPrefixRel : rawM.IsSetRelation I segment := by
    intro p hp
    obtain ⟨x,y,_,hc⟩ := hAppend.2.1.1 p hp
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
  exact ⟨next,segment,hSucc,hInvariant,hPrefixRestriction⟩

theorem recursive_valid (hM : FirstOrder.Theory.Models M nativeZF)
    (hCtx : Context hM w Q R top D mul e mark H C zero one u lengthBound Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule length history)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset length lengthBound) :
    Valid hM w Q R top D mul e mark H C length history := by
  let property : M.Carrier .set → Prop := Correct hM w Q R top D mul e mark H C zero one lengthBound Schedule
  let schema : Project.UnarySchema 14 := {
    body := correct 1 2 3 4 5 6 7 8 9 10 11 12 13 14 0
    freeClosed := correct_freeClosed .. }
  let env := ConstructionTowerIteration.operatorEnv w Q R top D mul e mark H C zero one lengthBound Schedule
  have he (index) : schema.denote env index ↔ property index :=
    correct_semantics hM (env.push index) 1 2 3 4 5 6 7 8 9 10 11 12 13 14 0
  exact recursive_cover_induction hM schema env (invariant := Valid hM w Q R top D mul e mark H C) he
    (fun hOrd hi hValid hop => (ConstructionTowerIteration.valid_step hM hCtx ⟨hOrd,hi,hValid⟩ hop).2)
    (fun hOrd hFn => valid_of_cover hM hOrd hFn) hRec hSub

model_theorem exists_valid ⟪constructibleOrderModel⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u lengthBound Schedule) :
    ∃ history, Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule lengthBound history ∧
      Valid hM w Q R top D mul e mark H C lengthBound history := by
  have hLength := hCtx.2.2.2.2.2.2.2.2.2.1
  obtain ⟨history,hRec⟩ := ConstructionTowerIteration.recursive_exists hM hOrder hCtx hLength
  exact ⟨history,hRec,recursive_valid hM hCtx hRec (fun _ h => h)⟩

/-- Actual recursive tower WITH the original full weighted diagram, all
fromBase maps/naturality, and exact internal time table. -/
model_theorem exists_tower ⟪constructibleOrderModel⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u lengthBound Schedule) :
    ∃ history Domains Muls Units Marks Heights Costs Incoming Origins Times E P F,
      Recursive hM w Q R top D mul e mark H C zero one lengthBound Schedule lengthBound history ∧
      Valid hM w Q R top D mul e mark H C lengthBound history ∧
      ConstructionTowerHistory.Charts lengthBound history Domains Muls Units Marks Heights Costs Incoming Origins Times ∧
      ForcingConditionGraphs.IdentityGraph lengthBound Times ∧
      ConstructionTowerTransitions.Order lengthBound E ∧
      ConstructionTowerTransitions.Matrix lengthBound history zero P F ∧
      ConstructionTowerDiagram.Data hM w Q R top D mul e mark H C lengthBound E Domains F Muls Units Marks Heights Costs Origins := by
  obtain ⟨history,hRec,hValid⟩ := exists_valid hM hOrder hCtx
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,hData⟩ :=
    ConstructionTowerDiagram.exists_data hM zero hCtx.2.2.2.2.2.2.2.2.2.1 hValid
  have hCopy := hCharts
  obtain ⟨_,_,_,_,_,_,_,_,cT⟩ := hCharts
  exact ⟨history,Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,
    hRec,hValid,hCopy,ConstructionTowerHistory.time_identity hValid.1 cT,hE,hF,hData⟩

end PPAC.Migration.ConstructionTowerIterationValidity
