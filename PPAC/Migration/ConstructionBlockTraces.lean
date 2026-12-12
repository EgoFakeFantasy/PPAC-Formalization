import PPAC.Migration.DefinableOperation
/- Pinned BlockTowers.Saturation.blockIndex/blockFunctor/blocks: retain one
actual inner execution per outer stage, independently of the queried word.
Consume CompleteRound.Built and map_succ_selected; do not rerun the round.
The existing nine-field Pack and L least-denote/function constructors suffice. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionSaturationIterationValidity
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionBlockTraces
ppac_model M in_universe u
open ConstructionTowerExecution (StepSet)
open ConstructionTowerTransitions (Before Matrix)
open ConstructionTowerHistory (Row Chart)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Recursive)
open ConstructionProbeMappedPath (NodeMap)
open ForcingSupportSize (MapsTo Injection Small)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 8192

open ConstructionRoundSelection (Pack)
open ForcingConditionGraphs (FunctionOn)

def Trace (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O code : M.Carrier .set) : Prop :=
  ∃ u A I indexTop default oldSchedule oldPlace r order J collapse inverse Schedule Place last
      history P F Steps Events Roots L,
    Pack J Schedule last history F Steps Events Roots L code ∧
    Context hM w Q R top D mul e mark H C zero one u J Schedule ∧
    ConstructionOrdinalSchedule.Data hM Requests K A I indexTop default oldSchedule oldPlace r order
      J collapse inverse Schedule Place last ∧ Small J mu ∧
    Recursive hM w Q R top D mul e mark H C zero one J Schedule J history ∧
    Matrix J history zero P F ∧ StepSet J Steps ∧
    ConstructionTowerExecution.Graph hM w Q R top D mul e mark H C zero one Schedule history F J Steps Events ∧
    Chart 8 Steps Events Roots ∧ Row history last W G unitW markW HW CW L O last ∧
    ConstructionTowerCardinality.AllSmall J history mu


project_model trace {m} (w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O code) ↔ Trace hM
  atom_rules [Data ↦ (model_args% ConstructionOrdinalScheduleSyntax.data)]
  using [ConstructionRoundSelection.pack, source_encoding, ConstructionTowerIterationCases.context,
    ConstructionOrdinalScheduleSyntax.data, project_source_rule ForcingSupportSize.small,
    ConstructionTowerIteration.recursive, ConstructionTowerTransitions.matrix,
    closure_rule (ConstructionTowerExecution.stepSet_freeClosed),
    interpretation_rule (ConstructionTowerExecution.stepSet_semantics), ConstructionTowerExecution.graph,
    ConstructionTowerHistory.chart 8, ConstructionTowerHistory.row, ConstructionTowerCardinality.allSmall]

theorem trace_exists (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O : M.Carrier .set} (h : ConstructionCompleteRound.Built hM w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O) :
    ∃ code, Trace hM w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O code := by
  obtain ⟨u,A,I,indexTop,default,oldSchedule,oldPlace,r,order,J,collapse,inverse,Schedule,Place,last,history,P,F,Steps,Events,Roots,L,h⟩ := h
  obtain ⟨code,hcode⟩ := ConstructionRoundSelection.pack_exists hM J Schedule last history F Steps Events Roots L
  exact ⟨code,u,A,I,indexTop,default,oldSchedule,oldPlace,r,order,J,collapse,inverse,Schedule,Place,last,history,P,F,Steps,Events,Roots,L,hcode,h⟩

/-- A trace of the actual selected round, with both original outer rows and
its original global inclusion retained. The code records the inner nine fields. -/
def At (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one K mu history F i code : M.Carrier .set) : Prop :=
  ∃ j raw Requests N mulN eN markN HN CN L f W G unitW markW HW CW NewOut baseW O,
    (Project.FirstOrderSemantics.reduct M).SuccessorOf j i ∧
    Row history i N mulN eN markN HN CN L f i ∧
    Row history j W G unitW markW HW CW NewOut baseW j ∧
    ConstructionSaturationStep.Picked hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    ConstructionSaturationStep.Candidate hM w Q R top N mulN eN markN HN CN zero one K mu raw ∧
    Pack W G unitW markW HW CW O Requests zero raw ∧
    Product F i j O ∧ NodeMap f O baseW ∧
    Trace hM w Q R top N mulN eN markN HN CN zero one K mu Requests W G unitW markW HW CW O code

def traceAt {m : Nat} (w Q R top zero one K mu history F i code : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
  (Project.Formula.isSuccessor (.bound 19) (.bound
  i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)) (.conj
  (ConstructionTowerHistory.row
  history.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 16 15 14
  13 12 11 10 9
  i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) (.conj
  (ConstructionTowerHistory.row
  history.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 19
  8 7 6 5 4 3 2 1 19) (.conj (ConstructionSaturationStep.picked
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  R.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  top.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 16 15
  14 13 12 11
  zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mu.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 18)
  (.conj (ConstructionSaturationStep.candidate
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  R.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  top.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 16 15
  14 13 12 11
  zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mu.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 18)
  (.conj (ConstructionRoundSelection.pack 8 7 6 5 4 3 0 17
  zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 18)
  (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product F.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 19 0))
  (.conj (ConstructionProbeMappedPathSyntax.nodeMap 9 0 1) (trace
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  R.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  top.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 16 15
  14 13 12 11
  zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mu.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 17 8 7
  6 5 4 3 0
  code.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)))))))))))))))))))))))))))))

theorem at_freeClosed {m : Nat} (w Q R top zero one K mu history F i code : Fin m) :
    (traceAt w Q R top zero one K mu history F i code).FreeClosed := by
  simp -implicitDefEqProofs [traceAt,Definitional.Formula.FreeClosed,Project.Formula.isSuccessor,ConstructionTowerHistory.row_freeClosed,ConstructionSaturationStep.picked_freeClosed,ConstructionSaturationStep.candidate_freeClosed,ConstructionRoundSelection.pack_freeClosed,ProjectSyntax.freeClosed,ConstructionProbeMappedPathSyntax.nodeMap_freeClosed,trace_freeClosed]

model_theorem at_semantics ⟪modelFormulaEnvironment⟫ (w Q R top zero one K mu history F i code : Fin m) :
    Project.Formula.satisfies env (traceAt w Q R top zero one K mu history F i code) ↔ At hM (env.bound w) (env.bound Q) (env.bound R) (env.bound top) (env.bound zero) (env.bound one) (env.bound K) (env.bound mu) (env.bound history) (env.bound F) (env.bound i) (env.bound code) := by
  simp only [traceAt,At,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_isSuccessor_iff,Project.Term.eval_bound,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),ConstructionTowerHistory.row_semantics hM,ConstructionSaturationStep.picked_semantics hM,ConstructionSaturationStep.candidate_semantics hM,ConstructionRoundSelection.pack_semantics hM,ForcingDiagramOrder.product_semantics (M := M),ConstructionProbeMappedPathSyntax.nodeMap_semantics hM,trace_semantics hM]
  rfl

theorem at_exists (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one K mu history F i j raw : M.Carrier .set}
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf j i)
    (h : ConstructionSaturationIterationValidity.SelectedAt hM w Q R top zero one K mu history F i j raw) :
    ∃ code, At hM w Q R top zero one K mu history F i code := by
  obtain ⟨Requests,N,mulN,eN,markN,HN,CN,L,f,W,G,unitW,markW,HW,CW,NewOut,baseW,O,
    hSource,hTarget,hPicked,hCandidate,hPack,hGlobal,hBase⟩ := h
  have hCandidateCopy := hCandidate
  obtain ⟨Requests',W',G',unitW',markW',HW',CW',O',hp,_,_,_,_,_,_,_,hBuilt⟩ := hCandidateCopy
  obtain ⟨eqW,eqG,eqUnit,eqMark,eqH,eqC,eqO,eqRequests,_⟩ :=
    ConstructionRoundSelection.pack_injective hp hPack
  subst W' G' unitW' markW' HW' CW' O' Requests'
  obtain ⟨code,hTrace⟩ := trace_exists hM hBuilt
  exact ⟨code,j,raw,Requests,N,mulN,eN,markN,HN,CN,L,f,W,G,unitW,markW,HW,CW,NewOut,baseW,O,hs,hSource,hTarget,hPicked,hCandidate,hPack,hGlobal,hBase,hTrace⟩

def PickedAt (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one K mu history F i code : M.Carrier .set) : Prop :=
  At hM w Q R top zero one K mu history F i code ∧ ∀ other, At hM w Q R top zero one K mu history F i other →
    ¬ InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M) other code

def pickedAt {m : Nat} (w Q R top zero one K mu history F i code : Fin m) : Project.Formula 1 m :=
  (.conj (traceAt w Q R top zero one K mu history F i code) (.forallE (.imp (traceAt w.succ Q.succ R.succ top.succ
  zero.succ one.succ K.succ mu.succ history.succ F.succ i.succ 0) (.neg (InnerModel.js_less_m (.bound 0) (.bound
  code.succ))))))

certify_project_model pickedAt {m} (w Q R top zero one K mu history F i code) ↔ PickedAt hM
  using [closure_rule at_freeClosed, interpretation_rule (at_semantics hM), closure_rule (InnerModel.js_less_m_freeClosed),
    interpretation_rule (InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)))]

model_theorem pickedAt_exists ⟪constructibleOrderModel⟫
    {w Q R top zero one K mu history F i : M.Carrier .set} (h : ∃ code, At hM w Q R top zero one K mu history F i code) :
    ∃ code, PickedAt hM w Q R top zero one K mu history F i code := by
  let schema : Project.UnarySchema 11 := {
    body := traceAt 1 2 3 4 5 6 7 8 9 10 11 0
    freeClosed := at_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 11 := {
    bound := (Fin.cases w (Fin.cases Q (Fin.cases R (Fin.cases top (Fin.cases zero (Fin.cases one (Fin.cases K (Fin.cases mu (Fin.cases history (Fin.cases F (fun _ => i))))))))))), free := fun _ => i }
  have he code : schema.denote env code ↔ At hM w Q R top zero one K mu history F i code :=
    at_semantics hM (env.push code) 1 2 3 4 5 6 7 8 9 10 11 0
  obtain ⟨code,hcode,hmin⟩ := ConstructionRoundSelection.least_denote hM hOrder schema env
    (h.elim fun code hc => ⟨code,(he code).mpr hc⟩)
  exact ⟨code,(he code).mp hcode,fun other ho => hmin other ((he other).mpr ho)⟩

model_theorem pickedAt_unique ⟪constructibleOrderModel⟫
    {w Q R top zero one K mu history F i x y : M.Carrier .set}
    (hx : PickedAt hM w Q R top zero one K mu history F i x) (hy : PickedAt hM w Q R top zero one K mu history F i y) : x = y := by
  rcases hOrder.2.2.1 x y with he | hxy | hyx
  · exact he
  · exact False.elim (hy.2 x hx.1 hxy)
  · exact False.elim (hx.2 y hy.1 hyx)

/-- An internal function of the outer stage alone; all word queries reuse it. -/
def Family (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one K mu history F kappa traces : M.Carrier .set) : Prop :=
  FunctionOn kappa traces ∧ ∀ i code, PureKuratowski.PairMember M i code traces ↔
    (Project.FirstOrderSemantics.reduct M).mem i kappa ∧ PickedAt hM w Q R top zero one K mu history F i code

/-- Construct the whole family from the already-selected outer successors. -/
model_theorem exists_family ⟪constructibleOrderModel⟫
    {w Q R top zero one K mu history F kappa : M.Carrier .set}
    (hSelected : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i kappa →
      ∃ j raw, (Project.FirstOrderSemantics.reduct M).SuccessorOf j i ∧
        ConstructionSaturationIterationValidity.SelectedAt hM w Q R top zero one K mu history F i j raw) :
    ∃ traces, Family hM w Q R top zero one K mu history F kappa traces := by
  bind_model_schema schema env he := pickedAt [w, Q, R, top, zero, one, K, mu, history, F]
    free_at kappa in_model M using hM (i code) => PickedAt hM w Q R top zero one K mu history F i code
  let op : DefinableOperation (M := M) kappa (PickedAt hM w Q R top zero one K mu history F) := by
    refine ⟨_,schema,env,he,?_,?_⟩
    · intro i hi
      obtain ⟨j,raw,hs,hSelected⟩ := hSelected i hi
      exact pickedAt_exists hM hOrder (at_exists hM hs hSelected)
    · exact fun _ _ _ _ hx hy => pickedAt_unique hM hOrder hx hy
  exact op.graph_on hM

/-- Consume the actual fixed outer recursion and its global matrix. No
complete-round witnesses or per-stage selection are assumed by the caller. -/
model_theorem recursive_family ⟪orderedModelWithDirectedChoice⟫
    {w Q R top D mul e mark H C zero one u K mu B history P F kappa : M.Carrier .set}
    (hCtx : ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B)
    (hRec : ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history)
    (hF : Matrix B history zero P F)
    (hk : (Project.FirstOrderSemantics.reduct M).mem kappa B) :
    ∃ traces, Family hM w Q R top zero one K mu history F kappa traces := by
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hB,_⟩ := hCtxCopy
  apply exists_family hM hOrder
  intro i hi
  obtain ⟨j,hj,hs,_⟩ := ConstructionCompleteRound.successor_before_last hM hB hk hi
  obtain ⟨raw,hSelected⟩ := ConstructionSaturationIterationValidity.map_succ_selected hM hOrder hChoice
    hCtx hRec hF (hB.transitive kappa hk i hi) hj hs
  exact ⟨j,raw,hs,hSelected⟩

/-- Expose the nine fields from the SAME fixed trace row, ready for the
existing Field/Chart syntax. No word, finite support or query parameter. -/
theorem family_row_with_bounds (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one K mu history F kappa traces i : M.Carrier .set}
    (hf : Family hM w Q R top zero one K mu history F kappa traces) (hi : (Project.FirstOrderSemantics.reduct M).mem i kappa) :
    ∃ J Schedule last inner Finner Steps Events Roots L,
      Row traces i J Schedule last inner Finner Steps Events Roots L ∧
      (Project.FirstOrderSemantics.reduct M).IsOrdinal J ∧
      (Project.FirstOrderSemantics.reduct M).SuccessorOf J last ∧
      ForcingWithTopCarrier.Empty (M := M) zero ∧ (Project.FirstOrderSemantics.reduct M).mem zero J := by
  obtain ⟨code,hcode,_⟩ := hf.1.2 i hi
  have hAt := ((hf.2 i code).mp hcode).2.1
  obtain ⟨j,raw,Requests,N,mulN,eN,markN,HN,CN,L0,f,W,G,unitW,markW,HW,CW,NewOut,baseW,O,
    _,_,_,_,_,_,_,_,hTrace⟩ := hAt
  obtain ⟨u,A,I,indexTop,default,oldSchedule,oldPlace,r,order,J,collapse,inverse,Schedule,Place,last,
    inner,P,Finner,Steps,Events,Roots,L,hPack,hCtx,hSchedule,_⟩ := hTrace
  obtain ⟨_,_,_,_,_,_,_,hz,_,hJ,_,_⟩ := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_,_,hs,_⟩ := hSchedule
  refine ⟨J,Schedule,last,inner,Finner,Steps,Events,Roots,L,⟨code,hcode,hPack⟩,hJ,?_,hz,?_⟩
  · intro x
    exact (hs x).trans (or_congr Iff.rfl
      ⟨by rintro rfl; exact fun _ => Iff.rfl, (ModelTransfer.extensionality hM).eq_of_same_members x last⟩)
  · exact SetTheory.Structure.IsOrdinal.empty_mem_of_nonempty
      (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) hJ ⟨last,hl⟩ hz

theorem family_row (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one K mu history F kappa traces i : M.Carrier .set}
    (hf : Family hM w Q R top zero one K mu history F kappa traces) (hi : (Project.FirstOrderSemantics.reduct M).mem i kappa) :
    ∃ J Schedule last inner Finner Steps Events Roots L,
      Row traces i J Schedule last inner Finner Steps Events Roots L := by
  obtain ⟨J,S,l,T,F',E,V,A,L,hRow,_⟩ := family_row_with_bounds hM hf hi
  exact ⟨J,S,l,T,F',E,V,A,L,hRow⟩

end PPAC.Migration.ConstructionBlockTraces
