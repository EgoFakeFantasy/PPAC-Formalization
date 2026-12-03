/- Pinned CompleteRounds.Round.probe / probe_transition / CompleteRound.probe.
The actual selected execution/root graphs define ONE probe at each eligible
position and cut. Internal Separation/function construction, no new selector. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionTowerExecution

namespace PPAC.Migration.ConstructionTowerProbeFamily
ppac_model M in_universe u
open ConstructionTowerExecution (StepSet)
open ConstructionTowerMapSucc (SelectedAt)
open ConstructionTowerTransitions (Before Matrix)
open ConstructionTowerValidity (Valid)
open ConstructionTowerHistory (Row Chart)
open ConstructionTowerIterationCases (Context)
open ConstructionTowerIteration (Recursive)
open ForcingSupportSize (MapsTo)
open ForcingConditionGraphs (FunctionOn)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 8192

def Positions (J Steps Schedule request k Inputs : M.Carrier .set) : Prop := ∀ i,
  (Project.FirstOrderSemantics.reduct M).mem i Inputs ↔
    (Project.FirstOrderSemantics.reduct M).mem i Steps ∧ PureKuratowski.PairMember M i request Schedule ∧
    ∃ j, (Project.FirstOrderSemantics.reduct M).mem j J ∧
      (Project.FirstOrderSemantics.reduct M).SuccessorOf j i ∧ Before j k

def ProbeAt (J F Roots i k p : M.Carrier .set) : Prop :=
  ∃ j root leg, (Project.FirstOrderSemantics.reduct M).mem j J ∧
    (Project.FirstOrderSemantics.reduct M).SuccessorOf j i ∧ Before j k ∧
    PureKuratowski.PairMember M i root Roots ∧ Product F j k leg ∧
    PureKuratowski.PairMember M root p leg


def probeAt {m : Nat} (J F Roots i k p : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.conj (.mem (.bound (2 : Fin (m+3))) (.bound J.succ.succ.succ)) (.conj
  (Project.Formula.isSuccessor (.bound (2 : Fin (m+3))) (.bound i.succ.succ.succ)) (.conj
  (ConstructionTowerTransitions.before (2 : Fin (m+3)) k.succ.succ.succ) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge Roots.succ.succ.succ i.succ.succ.succ (1 : Fin (m+3)))) (.conj
  (ProjectSyntax.encode id (ForcingDiagramOrder.product F.succ.succ.succ (2 : Fin (m+3)) k.succ.succ.succ (0
  : Fin (m+3)))) (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+3)) (1 : Fin (m+3))
  p.succ.succ.succ))))))))))

interpret_project_formula probeAt {m} (J F Roots i k p) ↔ ProbeAt
  closed_with [ProjectSyntax.freeClosed, Project.Formula.isSuccessor, ConstructionTowerTransitions.before_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    Project.Formula.satisfies_isSuccessor_iff, ConstructionTowerTransitions.before_semantics hM,
    ForcingDiagramOrder.product_semantics (M := M)]


theorem exists_positions (hM : FirstOrder.Theory.Models M nativeZF)
    (J Steps Schedule request k : M.Carrier .set) :
    ∃ Inputs, Positions J Steps Schedule request k Inputs := by
  let schema : Project.UnarySchema 4 := {
    body := .conj (ProjectSyntax.encode id (Source.SetLanguage.edge 2 0 3))
      (.existsE (.conj (.mem (.bound 0) (.bound 2))
        (.conj (Project.Formula.isSuccessor (.bound 0) (.bound 1))
          (ConstructionTowerTransitions.before 0 5))))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
      Project.Formula.isSuccessor,ConstructionTowerTransitions.before_freeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 4 := {
    bound := fun i => match i.val with | 0 => J | 1 => Schedule | 2 => request | _ => k,
    free := fun _ => J }
  have he (i) : schema.denote env i ↔ PureKuratowski.PairMember M i request Schedule ∧
      ∃ j, (Project.FirstOrderSemantics.reduct M).mem j J ∧
        (Project.FirstOrderSemantics.reduct M).SuccessorOf j i ∧ Before j k := by
    change Project.Formula.satisfies (env.push i) schema.body ↔ _
    simp only [schema,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
      Project.Formula.satisfies_isSuccessor_iff,ConstructionTowerTransitions.before_semantics hM,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),KuratowskiZF.source_edge]
    rfl
  obtain ⟨Inputs,hI⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env Steps
  exact ⟨Inputs,fun i => (hI i).trans (and_congr_right (fun _ => he i))⟩

/-- The actual root table and actual target incoming function make the cut
value unique. No separately chosen pointwise witness may change it. -/
theorem probe_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C J history zero P F Steps Roots i k x y : M.Carrier .set}
    (hV : Valid hM w Q R top D mul e mark H C J history) (hF : Matrix J history zero P F)
    (hRoots : FunctionOn Steps Roots) (hx : ProbeAt J F Roots i k x) (hy : ProbeAt J F Roots i k y) : x = y := by
  obtain ⟨j,root,leg,hj,hs,hBefore,hroot,hLeg,hx⟩ := hx
  obtain ⟨j',root',leg',hj',hs',_,hroot',hLeg',hy⟩ := hy
  have eqJ := (ModelTransfer.extensionality hM).eq_of_same_members j j'
    (fun z => (hs z).trans (hs' z).symm)
  subst j'
  have eqRoot := ForcingConditionGraphs.function_unique hRoots hroot hroot'
  subst root'
  obtain ⟨pair,hPair,hPL⟩ := hLeg
  obtain ⟨pair',hPair',hPL'⟩ := hLeg'
  have eqPair := KuratowskiZF.code_unique hM hPair hPair'
  subst pair'
  have eqLeg := ForcingConditionGraphs.function_unique hF.2.1 hPL hPL'
  subst leg'
  have hLeg : Product F j k leg := ⟨pair,hPair,hPL⟩
  have hk := ((hF.2.2 j k leg).mp hLeg).2.1
  obtain ⟨A,m,u,a,HA,CA,KA,baseA,hRowA⟩ := hV.1.2 j hj
  obtain ⟨V,GV,unitV,markV,HV,CV,KV,baseV,hRowV⟩ := hV.1.2 k hk
  have hEntry := (ConstructionTowerTransitions.matrix_at hV.1 hF hj hk hBefore
    (ConstructionTowerValidity.row_field 6 hRowV)).mp hLeg
  have hMap := (hV.2.2.1 j k A m u a HA CA KA baseA V GV unitV markV HV CV KV baseV leg
    hj hk hBefore hRowA hRowV hEntry).1
  exact ForcingConditionGraphs.function_unique hMap.1.1.1.1 hx hy

/-- Construct the actual single-valued probe family at a fixed cut and retain
the exact source profile at that cut's SAME fromBase and distinguished mark. -/
theorem exists_family (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one u J Schedule history P F Steps Events Roots
      request a b node k V GV unitV markV HV CV KV baseV : M.Carrier .set}
    (hCtx : Context hM w Q R top D mul e mark H C zero one u J Schedule)
    (hRec : Recursive hM w Q R top D mul e mark H C zero one J Schedule J history)
    (hF : Matrix J history zero P F) (hSteps : StepSet J Steps)
    (hEvents : ConstructionTowerExecution.Graph hM w Q R top D mul e mark H C zero one Schedule history F J Steps Events)
    (hRoots : Chart 8 Steps Events Roots)
    (hCode : ConstructionRequestSchedule.ProbeCode zero a b node request)
    (hk : (Project.FirstOrderSemantics.reduct M).mem k J)
    (hCut : Row history k V GV unitV markV HV CV KV baseV k) :
    ∃ Inputs Family, Positions J Steps Schedule request k Inputs ∧ MapsTo Inputs V Family ∧
      (∀ i p, PureKuratowski.PairMember M i p Family ↔
        (Project.FirstOrderSemantics.reduct M).mem i Inputs ∧ ProbeAt J F Roots i k p) ∧
      ∀ i p, PureKuratowski.PairMember M i p Family →
        ConstructionRoundFresh.ProbeWitness w V GV markV baseV a b node p := by
  have hV := ConstructionTowerIterationValidity.recursive_valid hM hCtx hRec (fun _ h => h)
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hSchedule,_⟩ := hCtxCopy
  obtain ⟨Inputs,hInputs⟩ := exists_positions hM J Steps Schedule request k
  have build (i) (hi : (Project.FirstOrderSemantics.reduct M).mem i Inputs) :
      ∃ p, ProbeAt J F Roots i k p ∧ ConstructionRoundFresh.ProbeWitness w V GV markV baseV a b node p := by
    obtain ⟨hiS,hScheduleI,j,hj,hs,hBefore⟩ := (hInputs i).mp hi
    have hiJ := ((hSteps i).mp hiS).1
    obtain ⟨raw,req,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,root,
      V',GV',unitV',markV',HV',CV',KV',baseV',leg,
      hReq,hRowI,hRowJ,hRowK,hPicked,hPack,hStep,hDone,hO,hSource,hLeg,hProbe,_⟩ :=
      ConstructionTowerRequestCones.at_later hM hCtx hRec hF hiJ hj hk hs hBefore
    have eqReq := ForcingConditionGraphs.function_unique hSchedule hReq hScheduleI
    subst req
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := ConstructionTowerHistory.row_unique hV.1.1 hCut hRowK
    have hSelected : SelectedAt hM w Q R top D mul e mark H C zero one Schedule history F i j raw :=
      ⟨request,N,mulN,eN,markN,HN,CN,K,f,W,G,unitW,markW,HL,LC,NewOut,base,O,root,
        hReq,hRowI,hRowJ,hPicked,hPack,hStep,hDone,hO,hSource⟩
    have hRoot := ConstructionTowerExecution.selected_root hM hSteps hEvents hRoots hiJ hj hs hSelected hPack
    obtain ⟨ON,p,_,_,_,hp,_,hWitness,_⟩ := hProbe a b node hCode
    exact ⟨p,⟨j,root,leg,hj,hs,hBefore,hRoot,hLeg,hp⟩,hWitness⟩
  let schema : Project.BinarySchema 4 := {
    body := probeAt 2 3 4 1 5 0
    freeClosed := probeAt_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 4 := {
    bound := fun i => match i.val with | 0 => J | 1 => F | 2 => Roots | _ => k,
    free := fun _ => J }
  have he (i p) : schema.denote env i p ↔ ProbeAt J F Roots i k p :=
    probeAt_semantics hM ((env.push i).push p) 2 3 4 1 5 0
  have ht (i) (hi : (Project.FirstOrderSemantics.reduct M).mem i Inputs) : ∃ p, schema.denote env i p := by
    obtain ⟨p,hp,_⟩ := build i hi
    exact ⟨p,(he i p).mpr hp⟩
  have hu (i) (_ : (Project.FirstOrderSemantics.reduct M).mem i Inputs) (p q)
      (hp : schema.denote env i p) (hq : schema.denote env i q) : p = q :=
    probe_unique hM hV hF hRoots.1 ((he i p).mp hp) ((he i q).mp hq)
  obtain ⟨Family,hFamily,hFG⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env ht hu (by
      intro i p hi hp
      obtain ⟨q,hq,hWitness⟩ := build i hi
      have eq := probe_unique hM hV hF hRoots.1 ((he i p).mp hp) hq
      subst q
      obtain ⟨_,_,_,_,_,_,hProfile⟩ := hWitness
      exact hProfile.2.2.2.1)
  have hMap : MapsTo Inputs V Family := (ForcingSupportSize.native_mapsTo hM Inputs V Family).mpr hFamily
  have hGraph : ∀ i p, PureKuratowski.PairMember M i p Family ↔
      (Project.FirstOrderSemantics.reduct M).mem i Inputs ∧ ProbeAt J F Roots i k p :=
    fun i p => (hFG i p).trans (and_congr_right (fun _ => he i p))
  refine ⟨Inputs,Family,hInputs,hMap,hGraph,?_⟩
  intro i p hip
  obtain ⟨hi,hp⟩ := (hGraph i p).mp hip
  obtain ⟨q,hq,hWitness⟩ := build i hi
  have eq := probe_unique hM hV hF hRoots.1 hp hq
  subst q
  exact hWitness


/-- Literal source probe_transition, with the SAME root object and the actual
global transition table. Internal cut order and composition are consumed. -/
theorem transition (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C J history zero P F Roots i k l leg x : M.Carrier .set}
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hV : Valid hM w Q R top D mul e mark H C J history)
    (hF : Matrix J history zero P F) (hKL : Before k l)
    (hLeg : Product F k l leg) (hProbe : ProbeAt J F Roots i k x) :
    ∃ y, ProbeAt J F Roots i l y ∧ PureKuratowski.PairMember M x y leg := by
  obtain ⟨j,root,t,hj,hs,hJK,hRoot,hT,hRootX⟩ := hProbe
  have hk := ((hF.2.2 k l leg).mp hLeg).1
  have hl := ((hF.2.2 k l leg).mp hLeg).2.1
  have hJL : Before j l := by
    rcases hJK with hjk | he
    · rcases hKL with hkl | he
      · exact Or.inl ((hJ.mem hl).transitive k hkl j hjk)
      · subst l
        exact Or.inl hjk
    · subst j
      exact hKL
  obtain ⟨A,m,u,a,HA,CA,KA,baseA,hRowJ⟩ := hV.1.2 j hj
  obtain ⟨B,n,v,b,HB,CB,KB,baseB,hRowK⟩ := hV.1.2 k hk
  obtain ⟨V,GV,unitV,markV,HV,CV,KV,baseV,hRowL⟩ := hV.1.2 l hl
  have hEntryJK := (ConstructionTowerTransitions.matrix_at hV.1 hF hj hk hJK
    (ConstructionTowerValidity.row_field 6 hRowK)).mp hT
  have hEntryKL := (ConstructionTowerTransitions.matrix_at hV.1 hF hk hl hKL
    (ConstructionTowerValidity.row_field 6 hRowL)).mp hLeg
  have hMapJK := (hV.2.2.1 j k A m u a HA CA KA baseA B n v b HB CB KB baseB t
    hj hk hJK hRowJ hRowK hEntryJK).1
  have hMapKL := (hV.2.2.1 k l B n v b HB CB KB baseB V GV unitV markV HV CV KV baseV leg
    hk hl hKL hRowK hRowL hEntryKL).1
  have hxB := hMapJK.1.1.1.2 root x hRootX
  obtain ⟨y,hxy,_⟩ := hMapKL.1.1.1.1.2 x hxB
  obtain ⟨final,hFinal⟩ := ConstructionTowerTransitions.leg_total (i := j) hV.1
    (ConstructionTowerValidity.incoming_rows hM hV) hl
  have hGlobal : Product F j l final := (hF.2.2 j l final).mpr ⟨hj,hl,hFinal⟩
  have hEntryJL := (ConstructionTowerTransitions.matrix_at hV.1 hF hj hl hJL
    (ConstructionTowerValidity.row_field 6 hRowL)).mp hGlobal
  have hComp := hV.2.2.2.1 j k l KB KV t leg final hj hk hl hJK hKL
    (ConstructionTowerValidity.row_field 6 hRowK) (ConstructionTowerValidity.row_field 6 hRowL)
    hEntryJK hEntryKL hEntryJL
  exact ⟨y,⟨j,root,final,hj,hs,hJL,hRoot,hGlobal,(hComp root y).mpr ⟨x,hRootX,hxy⟩⟩,hxy⟩

end PPAC.Migration.ConstructionTowerProbeFamily
