/- Pinned OrbitAssignments.orbitAssignment_onto_at:362-382.
Transport the given StableAt name inversely, consume corrected_onto, and retain
that exact original name in the resulting full-root orbit assignment. -/
import PPAC.Migration.ForcingOrbitDensity
import PPAC.Migration.ForcingGermCorrectedOnto

namespace PPAC.Migration.ForcingOrbitOnto
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingComponentFibers (VertexFiber)
open ConstructionComponentCofinal (EncodedCommon Chain)
open ForcingProductSymmetry (orderFormula)
open ForcingStableAt (StableAt stableAt)
open ForcingGermCorrectedDensity (InverseCounts inverseCounts inverseCounts_freeClosed inverseCounts_semantics)
open ForcingOrbitAssignment (OrbitAssignment orbitAssignment corrected_reindex)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

model_theorem orbitAssignment_onto_at ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab tau d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps g inv act ac oldD oldVertex : Fin k)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    ⟪rankedRootCodes⟫
    (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (_hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env oldVertex))
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    ⟪diagramFibers⟫
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env oldD))
    (hg : Permutation (env I) (env g))
    (hgFix : CompositionGraph (env (rho 0)) (env g) (env q) (env q))
    (hInv : Permutation (env I) (env inv))
    (hInverse : ForcingConditionGraphs.InverseGraph (env g) (env inv))
    (hAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) (env inv) (env act))
    (hCohen : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env inv) (env ac))
    (hdd : PureKuratowski.PairMember M (env d) (env oldD) (env ac))
    (hMove : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env inv) (env vertex) (env oldVertex))
    (hStable : StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau)) :
    ∃ e label, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧ (Project.FirstOrderSemantics.reduct M).mem label (env I) ∧
      OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) label (env tau) := by
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hg
  have hReverse : ForcingConditionGraphs.InverseGraph (env inv) (env g) := fun x y => (hInverse y x).symm
  have hInvFix := ForcingDiagramCarrier.reverse hg hq hInverse hgFix
  obtain ⟨oldTau,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hAct).1 (env tau)
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hInv hg hReverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env inv) (env g) conj (env act) forward :=
    ⟨hp,hG,hInv,hg,hReverse,hConjPerm,hConj,hAct,hForward,hF⟩
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hOmegaSmall := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨hLabelsHS,hLabelsFix⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hOmegaSmall hLabelMap hTop hLabels
  have hBound := ForcingLocalNameTransport.bound_supported hM hp hG hLabelsHS hLabelsFix ((ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound)
  have hInvHq : (Project.FirstOrderSemantics.reduct M).mem (env inv) (env Hq) := by
    apply (hHq (env inv)).mpr
    refine ⟨(hG (env inv)).mpr hInv,?_⟩
    intro x hx
    obtain ⟨j,_,hjx⟩ := (hAq x).mp hx
    obtain ⟨_,y,hjy,hyx⟩ := (hInvFix j x).mp hjx
    have hy : y = x := ForcingConditionGraphs.function_unique hq.1.1 hjy hjx
    exact hy ▸ hyx
  have hRel := (ForcingProductFamily.mapRel_action (fun j => env (rho j)) (env inv) (env act)).mpr hAct
  have hOldStable := ForcingStableAt.permute hM env rho G F mul act
    hm hData hNormal hBound (hLabelsFix (env inv) ((hG (env inv)).mpr hInv) (env act) hRel) (hE (env inv) hInvHq (env act) hRel)
    hCohen hdd hMove hTau hStable
  have hOldD := (hp.2.2.1 (env oldD)).mp ((ForcingLocalTransport.part_permutation hCohen).1.2 (env d) (env oldD) hdd)
  let other : Fin (k+1) → M.Carrier .set := Fin.cases oldTau env
  let up : Fin k → Fin (k+1) := Fin.succ
  have henv (i : Fin k) : other (up i) = env i := rfl
  have hOtherRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up root) (up w) (up chain) (up codes) (up order)) id (up (rho 0)) (up I) (up (rho 2)) (up w)) other (env codes) (env order) (env (rho 6)) (env ranks) := by
    simpa only [ForcingOrdinalRanks.Ranks,ForcingOrdinalRanks.PredEntry,
      ForcingCohenSelection.mapRel_lift,ForcingCohenSelection.Lift,
      ForcingCodeSelection.mapRel_relation hM,id_eq,ForcingCodeRanks.selected_reindex env other up henv,henv] using hRanks
  have hOtherSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up root) (up w) (up chain) (up codes) (up order)) id (up (rho 0)) (up I) (up (rho 2)) (up w))
      other (env codes) (env ranks) (env (rho 6)) (env selection) := by
    simpa only [ForcingCollectedName.Collected,ForcingCollectedName.Entry,ForcingCollectedName.Admissible,
      ForcingCohenSelection.mapRel_lift,ForcingCohenSelection.Lift,
      ForcingCodeSelection.mapRel_relation hM,id_eq,ForcingCodeRanks.selected_reindex env other up henv,henv] using hSelection
  have hOtherCount := (ForcingOrbitDensity.inverseCounts_reindex hM env other up henv rho I mul w top selection r labelSet germGroup (env oldD)).mpr hCount
  have hStableInput := (ForcingGermCorrectedStable.stable_reindex env other up henv rho G F mul bound labels E (env oldD) (env oldVertex) oldTau).mpr hOldStable
  obtain ⟨f,oldLabel,hf,hdf,hOldLabel,hCorrected⟩ := ForcingGermCorrectedOnto.corrected_onto hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) (up oldVertex) (up codes) (up order) (up ranks) (up selection) (up group) (up r) (up rootIndex) (up rootU) (up rootA) (up rootH) (up rankBound) (up labelSet) (up tab) 0 (up oldD) (up germGroup) (up quotient) (up projection) (up reps) (up nonidentity) (up detectorDomain) (up detector) (up detectorSites) (up high) (up patternCarrier) (up patternOrder) (up selectorDomain) (up selector) (up diagrams) (up objImage) (up objects) (up arrows) (up mapImage) (up maps)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hNames hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hOldD hCommon hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hOtherCount hStableInput
  have hCorrectedOld := (corrected_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder f (env oldVertex) oldLabel oldTau).mp hCorrected
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  have hfc := ForcingLocalTransport.part_permutation hForwardCohen
  obtain ⟨e,hfe,_⟩ := hfc.1.1.2 f ((hp.2.2.1 f).mpr hf)
  have he := (hp.2.2.1 e).mp (hfc.1.2 f e hfe)
  have hBackD := ForcingAssignmentInvariant.cohen_inverse hp hReverse hCohen hForwardCohen hdd
  have hForwardOrder : ForcingCohenOrderAction.OrderPreserving fc := by
    obtain ⟨_,_,_,_,ht,_,_,hGraph⟩ := hForwardCohen
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  have hde := (hForwardOrder f (env oldD) e (env d) hfe hBackD).mpr hdf
  have hBackE := ForcingAssignmentInvariant.cohen_inverse hp hInverse hForwardCohen hCohen hfe
  have hLabelI : (Project.FirstOrderSemantics.reduct M).mem oldLabel (env I) := by
    obtain ⟨s,a,U,Os,hCode,hs,hFiber⟩ := hRootFiber
    obtain ⟨n,_,hn⟩ := (((hObjects s Os).mp hs).2 oldLabel).mp ((hFiber oldLabel).mp hOldLabel).1
    exact ((hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)).1.2 n oldLabel hn
  obtain ⟨label,hLabel,_⟩ := hg.1.1.2 oldLabel hLabelI
  exact ⟨e,label,he,hde,hg.1.2 oldLabel label hLabel,
    env g,env inv,env act,env ac,f,env oldVertex,oldTau,oldLabel,
    hg,hgFix,hInv,hInverse,hAct,hCohen,hBackE,hMove,hTau,hOldLabel,hLabel,hCorrectedOld⟩


end PPAC.Migration.ForcingOrbitOnto
