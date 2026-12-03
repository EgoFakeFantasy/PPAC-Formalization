/- Pinned BlockTowers.Saturation.blockStage_step.
Consume the same retained complete-round Trace and Realized block. Recover
its full outer terminal map from Valid; read the existing Out/Images.
No alternate round, image family, terminal carrier or Choice premise. -/
import PPAC.Migration.ConstructionSelectedAttachments
import PPAC.Migration.ConstructionBlockBoundary

namespace PPAC.Migration.ConstructionBlockAttachments
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid row_field)
open ConstructionTowerTransitions (Matrix)
open ConstructionRoundFields (ObjectFields MapFields)
open ConstructionRoundSelection (Pack)
open ConstructionBlockBoundary (Realized)
open ForcingConditionGraphs (function_input)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

/-- The attachment retains the same serialized execution and exact Out.
The inner source fields are witnesses from that execution, not a new tower. -/
def At (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one code V GV unitV J Out i j A0 A1 : M.Carrier .set) : Prop :=
  ∃ D mul e mark H C Schedule last history F Steps Events Roots L raw,
    Pack J Schedule last history F Steps Events Roots L code ∧
    ConstructionSelectedAttachments.At hM w Q R top D mul e mark H C zero one
      Schedule history F i j raw V GV unitV Out A0 A1

def Steps (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one code V GV unitV J Out Images : M.Carrier .set) : Prop :=
  ∀ i j A0 A1, (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J →
    (Project.FirstOrderSemantics.reduct M).SuccessorOf j i →
    PureKuratowski.PairMember M i A0 Images → PureKuratowski.PairMember M j A1 Images →
    At hM w Q R top zero one code V GV unitV J Out i j A0 A1

/-- Reconcile the two views of the SAME saved Pack, then consume the
accepted successor attachment producer without reconstructing any field. -/
theorem trace_steps (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O code after
      V GV unitV markV HV CV J Domains E F L Out Images : M.Carrier .set}
    (ht : ConstructionBlockTraces.Trace hM w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O code)
    (hd : ConstructionActualBlocks.Data code W after V J Domains E F L Out Images)
    (hV : ObjectFields hM w Q R top V GV unitV markV HV CV)
    (ha : MapFields hM w Q W V G GV unitW unitV markW markV HW CW HV CV after) :
    Steps hM w Q R top zero one code V GV unitV J Out Images := by
  obtain ⟨Schedule,last,history,EventsSet,Events,Roots,hpack,hchart,_,_,_,hresult,_,_⟩ := hd
  obtain ⟨u,A,I,indexTop,default,oldSchedule,oldPlace,r,order,J',collapse,inverse,Schedule',Place,last',
    history',P,F',EventsSet',Events',Roots',L',hpack',hctx,hschedule,_,hrec,hF,_,_,_,hrow,_⟩ := ht
  obtain ⟨eJ,eS,el,eh,eF,eSteps,eEvents,eRoots,eL⟩ := ConstructionRoundSelection.pack_injective hpack hpack'
  subst J' Schedule' last' history' F' EventsSet' Events' Roots' L'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hends,_⟩ := hschedule
  have hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf J last := by
    intro x
    constructor
    · intro hx
      rcases (hends x).mp hx with h | h
      · exact Or.inl h
      · subst x
        exact Or.inr (fun _ => Iff.rfl)
    · rintro (h | h)
      · exact (hends x).mpr (Or.inl h)
      · exact (hends x).mpr (Or.inr ((ModelTransfer.extensionality hM).eq_of_same_members x last h))
  intro i j A0 A1 hi hj hij hA0 hA1
  obtain ⟨raw,_,hAttached⟩ := ConstructionSelectedAttachments.map_succ hM
    hctx hrec hF hchart hs hrow hV ha hresult hi hj hij hA0 hA1
  exact ⟨D,mul,e,mark,H,C,Schedule,last,history,F,EventsSet,Events,Roots,L,raw,hpack,hAttached⟩

/-- Actual source blockStage_step: the target object and full afterRound
map follow from the original outer history, not extra caller assumptions. -/
theorem realized_steps (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu B history P outerF kappa
      V GV unitV markV HV CV terminalLegs baseV i code next N W fromBase after
      J Domains E F L Out Images : M.Carrier .set}
    (hv : Valid hM w Q R top D mul e mark H C B history)
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf B kappa)
    (hf : Matrix B history zero P outerF)
    (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)
    (ht : ConstructionBlockTraces.At hM w Q R top zero one K mu history outerF i code)
    (hd : Realized history outerF kappa V zero i code next N W fromBase after J Domains E F L Out Images) :
    Steps hM w Q R top zero one code V GV unitV J Out Images := by
  obtain ⟨next',raw,Requests,N',mulN,eN,markN,HN,CN,L0,f,W',G,unitW,markW,HW,CW,NewOut,baseW,O,
    hsucc,_,hrj,_,_,_,_,_,htrace⟩ := ht
  have en : next' = next := (ModelTransfer.extensionality hM).eq_of_same_members next' next
    (fun x => (hsucc x).trans (hd.1 x).symm)
  subst next'
  have eW : W' = W := ConstructionTowerHistory.field_unique 0 hv.1.1 (row_field 0 hrj) hd.2.2.1
  subst W'
  have hj : (Project.FirstOrderSemantics.reduct M).mem next B := by
    obtain ⟨raw,hraw,_⟩ := hrj
    exact function_input hv.1.1 hraw
  have hk := hs.predecessor_mem
  have hbefore := ConstructionActualBlocks.before_last hM hs hj
  have hAfter := (ConstructionTowerTransitions.matrix_at hv.1 hf hj hk hbefore (row_field 6 hr)).mp hd.2.2.2.2.1
  have ha := (hv.2.2.1 next kappa W G unitW markW HW CW NewOut baseW
    V GV unitV markV HV CV terminalLegs baseV after hj hk hbefore hrj hr hAfter).1
  have hV := (hv.2.1 kappa hk V GV unitV markV HV CV terminalLegs baseV hr).1
  exact trace_steps hM htrace hd.2.2.2.2.2.1 hV ha

/-- Every original selected outer round and every realization of its
literal range family have the required internal successor attachments. -/
theorem family_steps (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu B history P outerF kappa
      V GV unitV markV HV CV terminalLegs baseV traces i code next N W fromBase after
      J Domains E F L Out Images : M.Carrier .set}
    (hv : Valid hM w Q R top D mul e mark H C B history)
    (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf B kappa)
    (hf : Matrix B history zero P outerF)
    (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)
    (ht : ConstructionBlockTraces.Family hM w Q R top zero one K mu history outerF kappa traces)
    (hcode : PureKuratowski.PairMember M i code traces)
    (hd : Realized history outerF kappa V zero i code next N W fromBase after J Domains E F L Out Images) :
    Steps hM w Q R top zero one code V GV unitV J Out Images :=
  realized_steps hM hv hs hf hr ((ht.2 i code).mp hcode).2.1 hd

end PPAC.Migration.ConstructionBlockAttachments
