/- Pinned CellCuts.restrict_selected: construct the actual cell over the
retained base and its conservative simulation into the ORIGINAL fixed cell.
The original target presentation is never regenerated. -/
import PPAC.Migration.ConstructionSelectedCellRestriction

namespace PPAC.Migration.ConstructionRestrictedCellSimulation
ppac_model M in_universe u
open ConstructionProbePushout (Hom IsPushout SquareComm)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionProbePath (TerminalTable)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionCellGeneration (Generated)
open ConstructionProbeSimulation (EndpointLaws)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Complete preimage Probe, including its actual multiplication and indexed
generators, and the conservative pushout map into the supplied target. -/
def Probe (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero cut cutMul e D mul a b d node W unit G O P inc
      a0 b0 d0 node0 factor0 terminal0 target0 L0 C0 projection0 I0 act0 E0 W0 unit0 G0 K0 P0 O0 H : M.Carrier .set) : Prop :=
  PureKuratowski.PairMember M a0 a inc ∧ PureKuratowski.PairMember M b0 b inc ∧
    PureKuratowski.PairMember M d0 d inc ∧ NodeMap node0 inc node ∧
    ConstructionProbePushout.Presentation hM w zero cut cutMul e a0 b0 d0 node0 factor0 terminal0 target0 L0 C0 projection0 I0 act0 E0 W0 unit0 G0 K0 P0 O0 ∧
    TerminalTable w cut cutMul node0 a0 terminal0 ∧ Conservative cut W0 cutMul G0 O0 ∧
    LeftCancelMonoid W0 G0 unit0 ∧ Generated cut w W0 G0 unit0 O0 P0 ∧
    Hom W0 W G0 G unit0 unit H ∧ Conservative W0 W G0 G H ∧
    EndpointLaws inc H O0 O P0 P ∧ IsPushout D W0 W mul G0 G e unit0 unit O0 inc H O

/-- Source exists_preimage -> c.simulation f -> c.pushout f, Probe branch.
Reuse the fixed target's terminal table and old conservativity. -/
theorem probe (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero cut cutMul e D mul a b d node factor terminal target L C projection I act E W unit G K P O inc : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hmCut : LeftCancelMonoid cut cutMul e) (hcCut : Conical cut cutMul e)
    (hJCut : ConditionalJoins cut cutMul)
    (hA : ConstructionProbePushout.Presentation hM w zero D mul e a b d node factor terminal target L C projection I act E W unit G K P O)
    (hTerminal : TerminalTable w D mul node a terminal) (hOld : Conservative D W mul G O)
    (hbne : b ≠ e) (hdne : d ≠ e)
    (hInc : Hom cut D cutMul mul e e inc) (hCon : Conservative cut D cutMul mul inc)
    (hCovered : ConstructionCellPreimage.ProbeCovered inc a b d node) :
    ∃ a0 b0 d0 node0 factor0 terminal0 target0 L0 C0 projection0 I0 act0 E0 W0 unit0 G0 K0 P0 O0 H,
      Probe hM w zero cut cutMul e D mul a b d node W unit G O P inc
        a0 b0 d0 node0 factor0 terminal0 target0 L0 C0 projection0 I0 act0 E0 W0 unit0 G0 K0 P0 O0 H := by
  obtain ⟨a0,b0,d0,node0,ha,hb,hd,hNode,hPath,hb0,hb0ne,hd0,hd0ne⟩ :=
    ConstructionCellPreimage.probe_preimage hM hmCut hA.monoid hCon hInc hA.path hbne hdne hCovered
  obtain ⟨factor0,terminal0,target0,L0,C0,projection0,I0,act0,E0,W0,unit0,G0,K0,P0,O0,hB,hTerminal0,hOld0,_⟩ :=
    ConstructionMappedProbe.exists_presentation hM hw hz hzw hmCut hcCut hJCut hb0 hb0ne hd0 hd0ne hPath
  have hFactorMap := ConstructionProbeMappedPath.factor_map hB.path hInc.1 hNode hInc.2.2 hB.factors hA.factors
  have hTerminalMap := ConstructionProbeMappedPath.terminal_map hB.path hInc.1 hNode hInc.2.2 ha hTerminal0 hTerminal
  have hTable0 := ConstructionProbePath.table_laws hM hw hz hmCut hB.path hB.factors hTerminal0
  have hMeets0 := ConstructionProbeTransitions.meets_laws hM hw hmCut hB.path hB.factors hTable0
  have hTable := ConstructionProbePath.table_laws hM hw hz hA.monoid hA.path hA.factors hTerminal
  have hMeets := ConstructionProbeTransitions.meets_laws hM hw hA.monoid hA.path hA.factors hTable
  obtain ⟨letters,hLetters,_,hAlphabet⟩ := ConstructionProbeAlphabetMap.exists_alphabet_simulation hM
    hmCut hA.monoid hB.path hA.path hB.factors hA.factors hCon.1 hInc.2.2 hCon.2.1 hFactorMap
    hB.representatives hB.letters hB.projection_map hB.projection_law hB.equality
    hA.representatives hA.projection_map hA.equality hMeets0 hMeets hB.action hA.action
    hB.terminals_map hTerminalMap hB.target_law hA.target_law hB.exit_law hA.exit_law hd
  obtain ⟨H,_,hH,hConH,hEnd,hPush⟩ := ConstructionProbePushout.exists_pushout hB hA hw hz hzw
    hCon hInc.2.2 hAlphabet hb hInc.2.1 hd hFactorMap hTerminalMap hJCut hOld0 hOld hLetters
  have hm0 := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hmCut hB.alphabet hB.word hB.b_mem hB.old_unit hB.multiplication
  exact ⟨a0,b0,d0,node0,factor0,terminal0,target0,L0,C0,projection0,I0,act0,E0,W0,unit0,G0,K0,P0,O0,H,
    ha,hb,hd,hNode,hB,hTerminal0,hOld0,hm0,ConstructionCellGeneration.probe_generated hM hB hw hz hzw,
    hH,hConH,hEnd,hPush⟩

/-- Complete preimage Merger and literal map of its WHOLE prescription back
to the fixed original graph, together with actual conservative pushout. -/
def Merger (w n zero cut cutMul e D mul P W G unit O roots inc
    P0 C0 L0 projection0 A0 W0 T0 B0 G0 unit0 O0 roots0 H : M.Carrier .set) : Prop :=
  ConstructionRequestCarrier.WellFormed n cut P0 ∧ ConstructionMergerRelations.Valid n cut cutMul P0 ∧
    ConstructionMergerPrescriptionMap.Graph P0 inc P ∧
    ConstructionMergerPushout.Presentation w n zero cut cutMul e P0 C0 L0 projection0 A0 W0 T0 B0 G0 unit0 O0 roots0 ∧
    LeftCancelMonoid W0 G0 unit0 ∧ Conical W0 G0 unit0 ∧ Generated cut n W0 G0 unit0 O0 roots0 ∧
    Hom W0 W G0 G unit0 unit H ∧ Conservative W0 W G0 G H ∧
    SquareComm O0 inc H O ∧ NodeMap roots0 H roots ∧ IsPushout D W0 W mul G0 G e unit0 unit O0 inc H O

theorem merger (hM : FirstOrder.Theory.Models M nativeZF)
    {w n zero cut cutMul e D mul P C L projection A W T B G unit O roots inc : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hmCut : LeftCancelMonoid cut cutMul e) (hcCut : Conical cut cutMul e)
    (hJCut : ConditionalJoins cut cutMul)
    (hA : ConstructionMergerPushout.Presentation w n zero D mul e P C L projection A W T B G unit O roots)
    (hWell : ConstructionRequestCarrier.WellFormed n D P) (hValid : ConstructionMergerRelations.Valid n D mul P)
    (hInc : Hom cut D cutMul mul e e inc) (hCon : Conservative cut D cutMul mul inc)
    (hCovered : ConstructionCellPreimage.MergerCovered P inc) :
    ∃ P0 C0 L0 projection0 A0 W0 T0 B0 G0 unit0 O0 roots0 H,
      Merger w n zero cut cutMul e D mul P W G unit O roots inc P0 C0 L0 projection0 A0 W0 T0 B0 G0 unit0 O0 roots0 H := by
  obtain ⟨P0,hWell0,hP0,hValid0,hGraph⟩ := ConstructionCellPreimage.merger_preimage hM
    hmCut hA.monoid hCon hInc hWell hA.prescription hValid hCovered
  obtain ⟨C0,L0,projection0,A0,W0,T0,B0,G0,unit0,O0,roots0,hB,hm0,hc0⟩ :=
    ConstructionMappedMerger.exists_conical_presentation hM hw hz hzw hmCut hcCut hP0 hValid0
  have hMap := ConstructionMergerPrescriptionMap.mapped hM hGraph
  obtain ⟨H,hH,hRoots,_,hPush⟩ := ConstructionMergerPushout.exists_pushout hM hB hA hw hz hzw hInc hMap
  have hConH := ConstructionMergerWordTransport.simulation_conservative hB hA hM hw hz hzw
    hCon hInc.2.2 hInc.2.1 hMap hJCut hH hPush.1 hRoots
  exact ⟨P0,C0,L0,projection0,A0,W0,T0,B0,G0,unit0,O0,roots0,H,
    hWell0,hValid0,hGraph,hB,hm0,hc0,ConstructionCellGeneration.merger_generated hM hB hw hz hzw,
    hH,hConH,hPush.1,hRoots,hPush⟩

end PPAC.Migration.ConstructionRestrictedCellSimulation
