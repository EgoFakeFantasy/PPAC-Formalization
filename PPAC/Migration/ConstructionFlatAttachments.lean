/- Pinned BlockTower.flatten.step: SAME actual stages and final monoid.
The final top and inter-block boundary are identity steps; each proper
inner successor consumes the actual block attachment. -/
import PPAC.Migration.ConstructionBlockAttachments
import PPAC.Migration.ConstructionFlatTimeline

namespace PPAC.Migration.ConstructionFlatAttachments
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid)
open ConstructionTowerTransitions (Matrix)
open ConstructionBlockBoundary (Realized)
open ConstructionBlockCuts (Cut)
open ConstructionFirstAppearance (Cover Timeline)
open ForcingConditionGraphs (FunctionOn function_unique)
open ForcingWithTopCarrier (Empty)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def Step (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q values top zero one traces V GV unitV A0 A1 : M.Carrier .set) : Prop :=
  A0 = A1 ∨ ∃ i code J Out j k, PureKuratowski.PairMember M i code traces ∧
    ConstructionBlockAttachments.At hM w Q values top zero one code V GV unitV J Out j k A0 A1

def Next (I R c d : M.Carrier .set) : Prop := Cover I R c d ∨ Empty (M := M) c ∧ d = c

/-- Every internal index has its original successor, with the same two
stage sets. The final top is kept as an identity step. -/
def Steps (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q values top zero one traces V GV unitV I R S : M.Carrier .set) : Prop :=
  ∀ c, (Project.FirstOrderSemantics.reduct M).mem c I →
    ∃ d, Next I R c d ∧ ∀ A0 A1,
      PureKuratowski.PairMember M c A0 S → PureKuratowski.PairMember M d A1 S →
      Step hM w Q values top zero one traces V GV unitV A0 A1

/-- Exact set equality is already available; use it to read the original
Images edge rather than merely transferring element membership. -/
theorem image_at (hM : FirstOrder.Theory.Models M nativeZF)
    {P history outerF kappa V zero traces I S i j c code next N W fromBase after
      J Domains E F L Out Images A0 : M.Carrier .set}
    (ht : FunctionOn kappa traces) (hf : FunctionOn P outerF)
    (hg : ConstructionFlatStages.Graph history outerF kappa V zero traces I S)
    (hc : Cut i j c) (hcI : (Project.FirstOrderSemantics.reduct M).mem c I)
    (hcode : PureKuratowski.PairMember M i code traces)
    (hr : Realized history outerF kappa V zero i code next N W fromBase after J Domains E F L Out Images)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hA0 : PureKuratowski.PairMember M c A0 S) : PureKuratowski.PairMember M j A0 Images := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hresult,_,_⟩ := hr.2.2.2.2.2.1
  obtain ⟨A1,hA1,_⟩ := hresult.2.2.2.2.1.1.2 j hj
  have hvalue : ConstructionFlatStages.Value history outerF kappa V zero traces i j A1 :=
    ⟨code,next,N,W,fromBase,after,J,Domains,E,F,L,Out,Images,hcode,hr,hA1⟩
  have eq := ConstructionFlatStages.value_unique hM ht hf
    ((ConstructionFlatStages.graph_cut hg hc hcI).mp hA0) hvalue
  exact eq ▸ hA1

/-- The actual flatten.step proof, including both identity branches.
All attachment premises are discharged by the retained outer execution. -/
theorem assembly (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q values top D mul e mark H C zero one K mu B history P outerF kappa
      V GV unitV markV HV CV terminalLegs baseV traces Indices A r I R S : M.Carrier .set}
    (hv : Valid hM w Q values top D mul e mark H C B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : Matrix B history zero P outerF)
    (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)
    (ht : ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces)
    (hd : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)
    (hg : ConstructionFlatStages.Graph history outerF kappa V zero traces I S) :
    Steps hM w Q values top zero one traces V GV unitV I R S := by
  intro c hcI
  have hdCopy := hd
  obtain ⟨_,_,hCarrier,_,_,hI,_,_⟩ := hdCopy
  rcases (hI c).mp hcI with he | ⟨p,hp,hsc⟩
  · exact ⟨c,Or.inr ⟨he,rfl⟩,fun _ _ h0 h1 => Or.inl (function_unique hg.1 h0 h1)⟩
  · obtain ⟨i,J,j,hi,hJi,hj,hpc⟩ := (hCarrier p).mp hp
    have hc : Cut i j c := ⟨p,hpc,hsc⟩
    obtain ⟨code,hcode,_⟩ := ht.1.2 i hi
    obtain ⟨next,N,W,fromBase,after,J',Domains,E,F,L,Out,Images,hreal⟩ :=
      ConstructionBlockBoundary.family_realized hM hv hindex.2.2.2.1 hf hr ht i code hcode
    have eqJ := function_unique hd.2.1.1 hJi (ConstructionFlatOuter.realized_index hM hd hi hcode hreal)
    subst J'
    obtain ⟨Schedule,last,inner,EventsSet,Events,Roots,hpack,_,_,_,_,_,_,_⟩ := hreal.2.2.2.2.2.1
    obtain ⟨hJ,hlast,hzero,_⟩ := ConstructionFlatTimeline.ends_at hM ht hcode hpack
    classical
    by_cases eqLast : j = last
    · subst j
      obtain ⟨upper,hupper,hiupper⟩ := hindex.2.1.isLimitOrdinal.2.2 i hi
      obtain ⟨next',hn,hs,_⟩ := ConstructionCompleteRound.successor_before_last hM hindex.1.1 hupper hiupper
      have en : next' = next := (ModelTransfer.extensionality hM).eq_of_same_members next' next
        (fun x => (hs x).trans (hreal.1 x).symm)
      subst next'
      obtain ⟨codeNext,hcodeNext,_⟩ := ht.1.2 next hn
      obtain ⟨nextNext,Nnext,Wnext,fromNext,afterNext,Jnext,DomainsNext,Enext,Fnext,Lnext,OutNext,ImagesNext,hrealNext⟩ :=
        ConstructionBlockBoundary.family_realized hM hv hindex.2.2.2.1 hf hr ht next codeNext hcodeNext
      have hJnext := ConstructionFlatOuter.realized_index hM hd hn hcodeNext hrealNext
      have hzNext := ConstructionFlatOuter.realized_zero hM ht hcodeNext hrealNext
      obtain ⟨d,hdI,hdCut⟩ := ConstructionBlockCuts.exists_cut hM hd hJnext hzNext
      have hCover := ConstructionBlockCuts.boundary_cover hM hindex.1.1 hd hJi hJnext
        hreal.1 hlast hzero hzNext hc hdCut
      refine ⟨d,Or.inl hCover,?_⟩
      intro A0 A1 hA0 hA1
      exact Or.inl (ConstructionBlockBoundary.boundary_equal hM hv.1.1 hf.2.1 hreal hrealNext hpack
        (image_at hM ht.1 hf.2.1 hg hc hcI hcode hreal hj hA0)
        (image_at hM ht.1 hf.2.1 hg hdCut hdI hcodeNext hrealNext hzNext hA1))
    · have hjLast : (Project.FirstOrderSemantics.reduct M).mem j last := by
        rcases (hlast j).mp hj with h | he
        · exact h
        · exact (eqLast ((ModelTransfer.extensionality hM).eq_of_same_members j last he)).elim
      obtain ⟨k,hk,hjk,_⟩ := ConstructionCompleteRound.successor_before_last hM hJ hlast.predecessor_mem hjLast
      obtain ⟨d,hdI,hdCut⟩ := ConstructionBlockCuts.exists_cut hM hd hJi hk
      have hCover := ConstructionBlockCuts.inner_cover hM hindex.1.1 hd hJi hk hjk hc hdCut
      have hSteps := ConstructionBlockAttachments.family_steps hM hv hindex.2.2.2.1 hf hr ht hcode hreal
      refine ⟨d,Or.inl hCover,?_⟩
      intro A0 A1 hA0 hA1
      exact Or.inr ⟨i,code,J,Out,j,k,hcode,hSteps j k A0 A1 hj hk hjk
        (image_at hM ht.1 hf.2.1 hg hc hcI hcode hreal hj hA0)
        (image_at hM ht.1 hf.2.1 hg hdCut hdI hcode hreal hk hA1)⟩

theorem cover_step (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q values top D mul e mark H C zero one K mu B history P outerF kappa
      V GV unitV markV HV CV terminalLegs baseV traces Indices A r I R S c d A0 A1 : M.Carrier .set}
    (hv : Valid hM w Q values top D mul e mark H C B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : Matrix B history zero P outerF)
    (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)
    (ht : ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces)
    (hd : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)
    (hg : ConstructionFlatStages.Graph history outerF kappa V zero traces I S)
    (hCover : Cover I R c d)
    (hA0 : PureKuratowski.PairMember M c A0 S) (hA1 : PureKuratowski.PairMember M d A1 S) :
    Step hM w Q values top zero one traces V GV unitV A0 A1 := by
  obtain ⟨d',hnext,hstep⟩ := assembly hM hv hindex hf hr ht hd hg c hCover.1
  rcases hnext with hc | ⟨he,rfl⟩
  · rcases ConstructionFirstAppearance.cover_le hM hd.2.2.2.2.2.2.1 hc hCover.2.1 hCover.2.2.1 with eq | hlt
    · subst d'
      exact hstep A0 A1 hA0 hA1
    · exact (hCover.2.2.2 d' hc.2.1 hc.2.2.1 hlt).elim
  · obtain ⟨i,J,j,_,_,_,q,_,hSingle⟩ := ConstructionBlockCuts.source_cut hM hd hCover.2.2.1
    exact (ForcingWithTopCarrier.single_nonempty hSingle he).elim

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q values top D mul e mark H C zero one u K mu B history P outerF kappa
      V mulV unitV markV HV CV terminalLegs baseV : M.Carrier .set}
    (hctx : ConstructionSaturationIterationCases.Context hM w Q values top D mul e mark H C zero one u K mu B)
    (hrec : ConstructionSaturationIteration.Recursive hM w Q values top D mul e mark H C zero one K mu B B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : ConstructionTowerTransitions.Matrix B history zero P outerF)
    (hr : Row history kappa V mulV unitV markV HV CV terminalLegs baseV kappa) :
    ∃ traces Indices A r I R S ODomains OE OImages bottom,
      ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces ∧
      ConstructionBlockIndex.Data hM kappa traces Indices A r I R ∧
      ConstructionFlatStages.Result history outerF kappa V zero traces I S ∧
      ConstructionBlockContinuity.OuterData B history outerF terminalLegs V ODomains OE OImages ∧
      ConstructionFlatOuter.Bottoms kappa zero S OImages ∧ ConstructionFlatOuter.Covers V I R S ∧
      Timeline hM V I R bottom S ∧
      Steps hM w Q values top zero one traces V mulV unitV I R S := by
  obtain ⟨traces,Indices,A,r,I,R,S,ODomains,OE,OImages,bottom,ht,hd,hS,ho,hb,hcovers,hTimeline⟩ :=
    ConstructionFlatTimeline.construction hM hOrder hChoice hctx hrec hindex hf hr
  have hv := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice hctx hrec (fun _ h => h)).1
  exact ⟨traces,Indices,A,r,I,R,S,ODomains,OE,OImages,bottom,ht,hd,hS,ho,hb,hcovers,hTimeline,
    assembly hM hv hindex hf hr ht hd hS.1⟩

end PPAC.Migration.ConstructionFlatAttachments
