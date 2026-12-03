/- Pinned CellTowers.stepCell/coefficients/dependencies.
Encode the COMPLETE actual presentation, its terminal embedding and the
existing parameter/support/dependency graphs in ONE internal record. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionFlatAttachments

namespace PPAC.Migration.ConstructionStepCell
ppac_model M in_universe u
open ConstructionRoundSelection (Pack)
open ConstructionProbePushout (Hom)
open ConstructionAttachmentCoefficients (OldFixed)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingSupportSize (Injection)
open ForcingSupportedNames (Range)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Keep the multiplication typing already supplied by the actual range
producer. This witness is not a new premise on the original attachment. -/
def TypedProduct (D mul : M.Carrier .set) : Prop :=
  ∃ pairs, ConstructionProbeLetters.Representatives D D pairs ∧ ForcingSupportSize.MapsTo pairs D mul

def typedProduct {m : Nat} (D mul : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (ConstructionProbeLetters.representatives D.succ D.succ 0)
    (ProjectSyntax.encode id (Source.SetLanguage.mapsTo mul.succ 0 D.succ)))

certify_project_model typedProduct {m} (D mul) ↔ TypedProduct
  using [source_encoding, ConstructionProbeLetters.representatives,
    project_source_rule ForcingSupportSize.mapsTo]

def Probe (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero V GV unitV D R cell : M.Carrier .set) : Prop :=
  ∃ mul a b d node factor terminal target L C projection I act E W unit G K P O F
      p0 p1 presentation parameters old generators supports deps,
    Pack mul a b d node factor terminal target L p0 ∧
    Pack C projection I act E W unit G K p1 ∧
    Pack P O F p0 p1 zero zero zero zero presentation ∧
    LeftCancelMonoid D mul unitV ∧ Conical D mul unitV ∧ ConditionalJoins D mul ∧
    ConstructionProbePushout.Presentation hM w zero D mul unitV a b d node factor terminal target L C projection I act E W unit G K P O ∧
    Hom W V G GV unit unitV F ∧ Injection W V F ∧ OldFixed O F ∧ Range W F R ∧
    ConstructionCellParameters.ProbeParameters a b d node parameters ∧
    ConstructionCellParameters.Result w D w W V GV unitV O P F R parameters old generators supports deps ∧
    Pack zero presentation parameters old generators supports deps zero zero cell ∧ b ≠ unitV ∧ d ≠ unitV ∧
    ConstructionProbePath.TerminalTable w D mul node a terminal ∧
    ConstructionProbeConservative.Conservative D W mul G O ∧
    ConstructionConservativeHull.Closure V GV unitV D ∧ ConstructionConservativeHull.ProductGraph D GV mul ∧ TypedProduct D mul

def Merger (w zero one V GV unitV D R cell : M.Carrier .set) : Prop :=
  ∃ mul n P C L projection A W T B G unit O roots F p0 presentation parameters old generators supports deps,
    Pack mul n P C L projection A W T p0 ∧
    Pack B G unit O roots F p0 zero zero presentation ∧
    (Project.FirstOrderSemantics.reduct M).mem n w ∧
    LeftCancelMonoid D mul unitV ∧ Conical D mul unitV ∧ ConditionalJoins D mul ∧
    ConstructionMergerRelations.Valid n D mul P ∧
    ConstructionMergerPushout.Presentation w n zero D mul unitV P C L projection A W T B G unit O roots ∧
    Hom W V G GV unit unitV F ∧ Injection W V F ∧ OldFixed O F ∧ Range W F R ∧
    ConstructionCellParameters.MergerParameters P parameters ∧
    ConstructionCellParameters.Result w D n W V GV unitV O roots F R parameters old generators supports deps ∧
    Pack one presentation parameters old generators supports deps zero zero cell ∧ LeftCancelMonoid W G unit ∧ Conical W G unit ∧
    ConstructionConservativeHull.Closure V GV unitV D ∧ ConstructionConservativeHull.ProductGraph D GV mul ∧ ConstructionRequestCarrier.WellFormed n D P ∧ TypedProduct D mul

def Data (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one V GV unitV D R cell : M.Carrier .set) : Prop :=
  Probe hM w zero V GV unitV D R cell ∨ Merger w zero one V GV unitV D R cell

def DependencyField (zero cell deps : M.Carrier .set) : Prop :=
  ∃ tag presentation parameters old generators supports,
    Pack tag presentation parameters old generators supports deps zero zero cell

theorem dependencyField_unique {zero cell deps other : M.Carrier .set}
    (h : DependencyField zero cell deps) (h' : DependencyField zero cell other) : deps = other := by
  obtain ⟨_,_,_,_,_,_,hp⟩ := h
  obtain ⟨_,_,_,_,_,_,hp'⟩ := h'
  exact (ConstructionRoundSelection.pack_injective hp hp').2.2.2.2.2.2.1

/-- Reading the fixed code gives the SAME support and dependency graphs
for every queried word; the whole complete cell remains in its payload. -/
theorem dependencies (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV D R cell : M.Carrier .set}
    (h : Data hM w zero one V GV unitV D R cell) :
    ∃ deps, DependencyField zero cell deps ∧ ConstructionCountableConservativeHull.Dependencies w R deps := by
  rcases h with h | h
  · obtain ⟨mul,a,b,d,node,factor,terminal,target,L,C,projection,I,act,E,W,unit,G,K,P,O,F,
      p0,p1,presentation,parameters,old,generators,supports,deps,
      _,_,_,_,_,_,_,_,_,_,_,_,hResult,hPack,_,_,_,_,_,_⟩ := h
    exact ⟨deps,⟨zero,presentation,parameters,old,generators,supports,hPack⟩,hResult.2.2.2.2.2.2⟩
  · obtain ⟨mul,n,P,C,L,projection,A,W,T,B,G,unit,O,roots,F,p0,presentation,parameters,old,generators,supports,deps,
      _,_,_,_,_,_,_,_,_,_,_,_,_,hResult,hPack,_,_,_,_,_⟩ := h
    exact ⟨deps,⟨one,presentation,parameters,old,generators,supports,hPack⟩,hResult.2.2.2.2.2.2⟩

/-- Use the retained mapped presentation and actual embedding. The
Merger internal finite index is recovered from the ORIGINAL Request. -/
model_theorem from_attached ⟪constructibleOrderModel⟫
    {w zero one D0 mul0 e0 request N mulN eN markN f W G unit O roots V GV unitV leg nextLeg S R : M.Carrier .set}
    ⟪omegaWithZero⟫ (hne : zero ≠ one)
    (hRequest : ConstructionRequestSchedule.Request w D0 mul0 e0 zero one request)
    (h : ConstructionSelectedAttachments.Attached hM w zero one request N mulN eN markN f W G unit O roots V GV unitV leg nextLeg S R) :
    ∃ cell, Data hM w zero one V GV unitV S R cell := by
  rcases h with ⟨a,b,node,fa,fb,mapped,_,_,_,_,h⟩ | ⟨n,P,PN,hCode,_,h⟩
  · obtain ⟨basePairs,mulS,inc,baseInv,aa,bb,dd,nn,factor,terminal,target,L,C,projection,I,act,E,WW,uu,GG,K,PP,OO,gen,H,inv,F,hBase,hMapped⟩ := h
    obtain ⟨hBaseClosed,hBasePairs,hBaseMap,hBaseProduct,hm,hc,hJ,_⟩ := hBase
    obtain ⟨_,_,_,_,hA,hTerminal,hCons,_,_,_,_,_,_,_,_,hF,hInj,_,hFixed,hRange,hbne,hdne⟩ := hMapped
    obtain ⟨parameters,old,generators,supports,deps,hParams,hResult⟩ :=
      ConstructionCellParameters.actual_probe hM hOrder hw hz hzw hA hF hFixed hRange
    obtain ⟨p0,h0⟩ := ConstructionRoundSelection.pack_exists hM mulS aa bb dd nn factor terminal target L
    obtain ⟨p1,h1⟩ := ConstructionRoundSelection.pack_exists hM C projection I act E WW uu GG K
    obtain ⟨presentation,hp⟩ := ConstructionRoundSelection.pack_exists hM PP OO F p0 p1 zero zero zero zero
    obtain ⟨cell,hcell⟩ := ConstructionRoundSelection.pack_exists hM zero presentation parameters old generators supports deps zero zero
    exact ⟨cell,Or.inl ⟨mulS,aa,bb,dd,nn,factor,terminal,target,L,C,projection,I,act,E,WW,uu,GG,K,PP,OO,F,
      p0,p1,presentation,parameters,old,generators,supports,deps,h0,h1,hp,hm,hc,hJ,hA,hF,hInj,hFixed,hRange,hParams,hResult,hcell,hbne,hdne,hTerminal,hCons,hBaseClosed,hBaseProduct,basePairs,hBasePairs,hBaseMap⟩⟩
  · have hn : (Project.FirstOrderSemantics.reduct M).mem n w := by
      rcases hRequest with ⟨a,b,node,hProbe,_⟩ | ⟨n',P',hCode',hn,_⟩
      · exact (ConstructionRequestSchedule.code_disjoint hne hProbe hCode).elim
      · have en := (ConstructionRequestSchedule.merger_code_injective hCode hCode').1
        exact en ▸ hn
    obtain ⟨basePairs,mulS,inc,baseInv,PP,C,L,projection,A,WW,T,B,GG,uu,OO,rr,H,inv,F,hBase,hMapped⟩ := h
    obtain ⟨hBaseClosed,hBasePairs,hBaseMap,hBaseProduct,hm,hc,hJ,_⟩ := hBase
    obtain ⟨hGraph,hValid,hA,hmW,hcW,_,_,_,_,_,_,_,hF,hInj,_,hFixed,hRange⟩ := hMapped
    obtain ⟨parameters,old,generators,supports,deps,hParams,hResult⟩ :=
      ConstructionCellParameters.actual_merger hM hOrder hw hn hz hzw hA hF hFixed hRange
    obtain ⟨p0,h0⟩ := ConstructionRoundSelection.pack_exists hM mulS n PP C L projection A WW T
    obtain ⟨presentation,hp⟩ := ConstructionRoundSelection.pack_exists hM B GG uu OO rr F p0 zero zero
    obtain ⟨cell,hcell⟩ := ConstructionRoundSelection.pack_exists hM one presentation parameters old generators supports deps zero zero
    exact ⟨cell,Or.inr ⟨mulS,n,PP,C,L,projection,A,WW,T,B,GG,uu,OO,rr,F,p0,presentation,parameters,old,generators,supports,deps,
      h0,hp,hn,hm,hc,hJ,hValid,hA,hF,hInj,hFixed,hRange,hParams,hResult,hcell,hmW,hcW,hBaseClosed,hBaseProduct,ConstructionRequestCarrier.wellFormed_of_graph hGraph hA.prescription,basePairs,hBasePairs,hBaseMap⟩⟩

/-- Recover Context.Requests from the same serialized complete round.
The already selected original raw and both literal ranges stay unchanged. -/
model_theorem from_block ⟪constructibleOrderModel⟫
    {w Q values top zero one K mu history outerF i code V GV unitV J Out j k A0 A1 : M.Carrier .set}
    (ht : ConstructionBlockTraces.At hM w Q values top zero one K mu history outerF i code)
    (ha : ConstructionBlockAttachments.At hM w Q values top zero one code V GV unitV J Out j k A0 A1) :
    ∃ cell, Data hM w zero one V GV unitV A0 A1 cell := by
  obtain ⟨D,mul,e,mark,H,C,Schedule,last,inner,F,EventsSet,Events,Roots,L,raw,hpack,hSelected⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTrace⟩ := ht
  obtain ⟨u,A,I,indexTop,default,oldSchedule,oldPlace,r,order,J',collapse,inverse,Schedule',Place,last',
    inner',P,F',EventsSet',Events',Roots',L',hpack',hctx,_⟩ := hTrace
  obtain ⟨eJ,eS,el,eh,eF,eSteps,eEvents,eRoots,eL⟩ := ConstructionRoundSelection.pack_injective hpack hpack'
  subst J' Schedule' last' inner' F' EventsSet' Events' Roots' L'
  obtain ⟨hw,_,_,_,hone,_,_,hz,hzw,_,_,hRequests⟩ := hctx
  obtain ⟨request,N,mulN,eN,markN,HN,CN,KK,f,W,G,unitW,markW,HL,LC,NewOut,base,O,roots,leg,nextLeg,
    hReq,_,_,_,_,_,_,_,_,_,_,_,_,hAttached⟩ := hSelected
  exact from_attached hM hOrder hw hz hzw (ConstructionRequestSchedule.zero_ne_one hz hone) (hRequests j request hReq) hAttached

model_theorem from_step ⟪constructibleOrderModel⟫
    {w Q values top zero one K mu history outerF kappa traces V GV unitV A0 A1 : M.Carrier .set}
    (ht : ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces)
    (h : ConstructionFlatAttachments.Step hM w Q values top zero one traces V GV unitV A0 A1)
    (hne : A0 ≠ A1) : ∃ cell, Data hM w zero one V GV unitV A0 A1 cell := by
  rcases h with he | ⟨i,code,J,Out,j,k,hcode,ha⟩
  · exact (hne he).elim
  · exact from_block hM hOrder ((ht.2 i code).mp hcode).2.1 ha

project_model probe {m} (w zero V GV unitV D R cell) ↔ Probe hM
  atom_rules [
    Presentation ↦ (model_args% ConstructionProbePushoutSyntax.presentation),
    Hom ↦ (model_args% ConstructionProbePushoutSyntax.hom),
    Injection ↦ (ProjectSyntax.encode id (Source.SetLanguage.injection coord[0] coord[2] coord[1])),
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0]))),
    Conservative ↦ (model_args% ConstructionProbeConservativeSyntax.conservative)]
  using [ConstructionConservativeHull.closure, ConstructionConservativeHull.productGraph, extensional_eq,
    ConstructionProbePath.terminalTable, ConstructionProbeConservativeSyntax.conservative, source_encoding,
    project_source_rule ForcingDiagramPoset.leftCancelMonoid, project_source_rule ForcingDiagramPoset.conical,
    project_source_rule ForcingSupportSize.injection, project_source_rule ForcingSupportedNames.range,
    ConstructionRoundSelection.pack, ConstructionProbeSharedIntersections.conditionalJoins,
    ConstructionProbePushoutSyntax.presentation, ConstructionProbePushoutSyntax.hom,
    ConstructionAttachmentCoefficients.oldFixed, ConstructionCellParameters.probeParameters,
    ConstructionCellParameters.result, typedProduct]

def merger {m : Nat} (w zero one V GV unitV D R cell : Fin m) : Project.Formula 1 m :=
  project_from Merger {m} (w zero one V GV unitV D R cell) atom_rules [
    Hom ↦ (model_args% ConstructionProbePushoutSyntax.hom),
    Injection ↦ (ProjectSyntax.encode id (Source.SetLanguage.injection coord[0] coord[2] coord[1]))]

certify_project_model merger {m} (w zero one V GV unitV D R cell) ↔ Merger
  using [ConstructionRequestCarrier.wellFormed, ConstructionConservativeHull.closure,
    ConstructionConservativeHull.productGraph, source_encoding,
    project_source_rule ForcingDiagramPoset.leftCancelMonoid, project_source_rule ForcingDiagramPoset.conical,
    project_source_rule ForcingSupportSize.injection, project_source_rule ForcingSupportedNames.range,
    ConstructionRoundSelection.pack, ConstructionProbeSharedIntersections.conditionalJoins,
    ConstructionMergerRelations.valid, ConstructionMergerPushout.presentation,
    ConstructionProbePushoutSyntax.hom, ConstructionAttachmentCoefficients.oldFixed,
    ConstructionCellParameters.mergerParameters, ConstructionCellParameters.result, typedProduct]

def data {m : Nat} (w zero one V GV unitV D R cell : Fin m) : Project.Formula 1 m :=
  (.disj (probe w zero V GV unitV D R cell) (merger w zero one V GV unitV D R cell))

certify_project_model data {m} (w zero one V GV unitV D R cell) ↔ Data hM
  using [probe, merger]

def dependencyField {m : Nat} (zero cell deps : Fin m) : Project.Formula 1 m :=
  project_from DependencyField {m} (zero cell deps) atom_rules []

certify_project_model dependencyField {m} (zero cell deps) ↔ DependencyField
  using [ConstructionRoundSelection.pack]

end PPAC.Migration.ConstructionStepCell
