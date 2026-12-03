/- Pinned OrbitAssignments.orbitAssignment_total_at:333-358.
Move the actual label and condition to the representative component, consume
corrected_total, then transport the same local name back to the original vertex. -/
import PPAC.Migration.ForcingOrbitAssignment

namespace PPAC.Migration.ForcingOrbitDensity
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingComponentFibers (VertexFiber)
open ConstructionComponentCofinal (EncodedCommon Chain)
open ForcingProductSymmetry (orderFormula)
open ForcingGermDensity (OrdinalCount)
open ForcingGermCorrectedDensity (InverseCounts inverseCounts)
open ForcingOrbitAssignment (OrbitAssignment orbitAssignment corrected_reindex)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem inverseCounts_reindex (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : Fin k → M.Carrier .set) (other : Fin n → M.Carrier .set)
    (base : Fin k → Fin n) (he : ∀ i, other (base i) = env i) (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup : Fin k) (d : M.Carrier .set) :
    InverseCounts hM other (fun j => base (rho j)) (base I) (base mul) (base w) (base top)
      (base selection) (base r) (base labelSet) (base germGroup) d ↔
    InverseCounts hM env rho I mul w top selection r labelSet germGroup d := by
  have hR (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (orderFormula (base (rho 0)) (base mul)) other x y ↔
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  simp only [InverseCounts,OrdinalCount,ForcingPrincipalFilter.EqF,
    ForcingEquivariantMix.forces_order_congr hR,he]

theorem orbitAssignment_total_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps g inv act ac oldD oldVertex vertexLabels : Fin k)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G)) (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env Aq) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hRootA : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env rootA))
    (hRootH : ForcingLabelPermutations.Fixing (env G) (env rootA) (env rootH))
    (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env rootH) (env group))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env ranks) (env (rho 6)) (env selection))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (_hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env oldVertex))
    (hj : (Project.FirstOrderSemantics.reduct M).mem (env label) (env vertexLabels))
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hSys : ForcingEligibleSystem.System (env (rho 0)) (env objects) (env maps))
    (hFibers : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env oldD))
    (hg : Permutation (env I) (env g))
    (hgFix : CompositionGraph (env (rho 0)) (env g) (env q) (env q))
    (hInv : Permutation (env I) (env inv))
    (hInverse : ForcingConditionGraphs.InverseGraph (env g) (env inv))
    (hAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) (env inv) (env act))
    (hCohen : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env inv) (env ac))
    (hdd : PureKuratowski.PairMember M (env d) (env oldD) (env ac))
    (hMove : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env inv) (env vertex) (env oldVertex))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertex) (env vertexLabels)) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) (env label) tau := by
  have hLabelI : (Project.FirstOrderSemantics.reduct M).mem (env label) (env I) := by
    obtain ⟨s,a,U,Os,hCode,hs,hFiber⟩ := hVertexFiber
    obtain ⟨n,_,hn⟩ := (((hObjects s Os).mp hs).2 (env label)).mp ((hFiber (env label)).mp hj).1
    exact ((hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)).1.2 n (env label) hn
  obtain ⟨oldLabel,hLabel,_⟩ := hInv.1.1.2 (env label) hLabelI
  obtain ⟨oldFiber,hOldFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj
    (ForcingComponentMove.target_vertex hMove)
  have hMovedLabel := ForcingGermCorrectedDensity.label_move hM hm hInv hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hMove hVertexFiber hOldFiber hj hLabel
  have hFiberEq := hFibers (env q) (env root) (env oldVertex) (env labelSet) oldFiber hCommon hRootFiber hOldFiber
  have hOldLabel : (Project.FirstOrderSemantics.reduct M).mem oldLabel (env labelSet) := hFiberEq.symm ▸ hMovedLabel
  have hOldD := (hp.2.2.1 (env oldD)).mp ((ForcingLocalTransport.part_permutation hCohen).1.2 (env d) (env oldD) hdd)
  let other : Fin (k+1) → M.Carrier .set := Fin.cases oldLabel env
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
  have hOtherCount := (inverseCounts_reindex hM env other up henv rho I mul w top selection r labelSet germGroup (env oldD)).mpr hCount
  obtain ⟨f,tau,hf,hdf,hEntry,hCorrected⟩ := ForcingGermCorrectedDensity.corrected_total hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) (up oldVertex) (up codes) (up order) (up ranks) (up selection) (up group) (up r) (up rootIndex) (up rootU) (up rootA) (up rootH) (up rankBound) (up labelSet) (up tab) 0 (up oldD) (up germGroup) (up quotient) (up projection) (up reps) (up nonidentity) (up detectorDomain) (up detector) (up detectorSites) (up high) (up patternCarrier) (up patternOrder) (up selectorDomain) (up selector) (up diagrams) (up objImage) (up objects) (up arrows) (up mapImage) (up maps)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hOldD hCommon hOldLabel hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hOtherCount
  have hCorrectedOld := (corrected_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder f (env oldVertex) oldLabel tau).mp hCorrected
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hg
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  have hfc := ForcingLocalTransport.part_permutation hForwardCohen
  obtain ⟨e,hfe,_⟩ := hfc.1.1.2 f ((hp.2.2.1 f).mpr hf)
  have he := (hp.2.2.1 e).mp (hfc.1.2 f e hfe)
  have hReverse : ForcingConditionGraphs.InverseGraph (env inv) (env g) := fun x y => (hInverse y x).symm
  have hBackD := ForcingAssignmentInvariant.cohen_inverse hp hReverse hCohen hForwardCohen hdd
  have hForwardOrder : ForcingCohenOrderAction.OrderPreserving fc := by
    obtain ⟨_,_,_,_,ht,_,_,hGraph⟩ := hForwardCohen
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  have hde := (hForwardOrder f (env oldD) e (env d) hfe hBackD).mpr hdf
  have hBackE := ForcingAssignmentInvariant.cohen_inverse hp hInverse hForwardCohen hCohen hfe
  have hBackMove := ForcingComponentMove.move_inverse hInv hReverse hMove
  obtain ⟨s,a,U,A,Hfix,hCode,hRange,hFixing,hLocal⟩ := hEntry
  obtain ⟨sigma,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hForward).1 tau
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hg hInv hInverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env g) (env inv) conj forward (env act) :=
    ⟨hp,hG,hg,hInv,hInverse,hConjPerm,hConj,hForward,hAct,hF⟩
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hOmegaSmall := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨hLabelsHS,hLabelsFix⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hOmegaSmall hLabelMap hTop hLabels
  have hBound := ForcingLocalNameTransport.bound_supported hM hp hG hLabelsHS hLabelsFix ((ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound)
  obtain ⟨s0,a0,U0,R,hCode0,hNewCode,hs,hR,hComp⟩ := hBackMove
  obtain ⟨es,ea,eU⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
  subst s0; subst a0; subst U0
  obtain ⟨newRange,hImage,_⟩ := ForcingLabelConjugacy.exists_image hM hg.1 (J := A)
  obtain ⟨newFix,hNewFix⟩ := ForcingLabelPermutations.exists_fixing hM (env G) newRange
  have hNewRange := ForcingLocalNameTransport.range_image hRange hComp hImage
  have hNewLocal := ForcingLocalNameTransport.local_name_move hM hData hBound (ForcingTailGroup.range_subset hs.1 hRange) hImage hFixing hNewFix hLocal hTau
  have hInverseAction := ForcingProductCovariance.inverse hM hp hg hInverse hForward hAct
  have hBackTau := ForcingNameConjugacy.inverse_action hM (ForcingProductFamily.action_permutation hForward).1 (ForcingProductFamily.action_permutation hAct).1 hInverseAction (ForcingHS.isName hLocal.1.1) hTau
  exact ⟨e,sigma,he,hde,
    ⟨R,a,U,newRange,newFix,hNewCode,hNewRange,hNewFix,hNewLocal⟩,
    env g,env inv,env act,env ac,f,env oldVertex,tau,oldLabel,
    hg,hgFix,hInv,hInverse,hAct,hCohen,hBackE,hMove,hBackTau,hOldLabel,
    (hInverse oldLabel (env label)).mpr hLabel,hCorrectedOld⟩


end PPAC.Migration.ForcingOrbitDensity
