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

model_theorem inverseCounts_reindex (hM : FirstOrder.Theory.Models M nativeZF) ⟪assignmentReindexing⟫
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

/-- Ordinal ranks and the collected selection survive the same extension of the assignment. -/
model_theorem reindex_ranked_selection (hM : FirstOrder.Theory.Models M nativeZF) ⟪assignmentReindexing⟫
    (I G F mul q bound labels E root w chain codes order ranks selection : Fin k)
    (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env ranks) (env (rho 6)) (env selection)) :
    ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => base (rho j)) (base I) (base G) (base F) (base mul) (base q) (base bound) (base labels) (base E) (base root) (base w) (base chain) (base codes) (base order)) id (base (rho 0)) (base I) (base (rho 2)) (base w)) other (env codes) (env order) (env (rho 6)) (env ranks) ∧
    ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => base (rho j)) (base I) (base G) (base F) (base mul) (base q) (base bound) (base labels) (base E) (base root) (base w) (base chain) (base codes) (base order)) id (base (rho 0)) (base I) (base (rho 2)) (base w)) other (env codes) (env ranks) (env (rho 6)) (env selection) := by
  constructor
  · simpa only [ForcingOrdinalRanks.Ranks,ForcingOrdinalRanks.PredEntry,ForcingCohenSelection.mapRel_lift,
      ForcingCohenSelection.Lift,ForcingCodeSelection.mapRel_relation hM,id_eq,
      ForcingCodeRanks.selected_reindex env other base he,he] using hRanks
  · simpa only [ForcingCollectedName.Collected,ForcingCollectedName.Entry,ForcingCollectedName.Admissible,
      ForcingCohenSelection.mapRel_lift,ForcingCohenSelection.Lift,ForcingCodeSelection.mapRel_relation hM,
      id_eq,ForcingCodeRanks.selected_reindex env other base he,he] using hSelection

family_theorem orbitAssignment_total_at ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps g inv act ac oldD oldVertex vertexLabels : Fin k)
    ⟪assignedDiagramAndLabels⟫
    ⟪linkedCodeChain⟫
    ⟪rankedRootCodes⟫
    ⟪assignedDensityTables [hd => _hd]⟫
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env oldVertex))
    (hj : (Project.FirstOrderSemantics.reduct M).mem (env label) (env vertexLabels))
    ⟪ordinalSelectorResult⟫
    ⟪diagramFibers⟫
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env oldD))
    (hg : Permutation (env I) (env g))
    (hgFix : CompositionGraph (env (rho 0)) (env g) (env q) (env q))
    (hInv : Permutation (env I) (env inv))
    (hInverse : ForcingConditionGraphs.InverseGraph (env g) (env inv))
    (hAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) (env inv) (env act))
    ⟪linkCovariance [hc => hCohen, pi => inv, movedD => oldD, movedVertex => oldVertex]⟫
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
  obtain ⟨hOtherRanks,hOtherSelection⟩ := ForcingOrbitDensity.reindex_ranked_selection hM env other up henv rho
    I G F mul q bound labels E root w chain codes order ranks selection hRanks hSelection
  have hOtherCount := (inverseCounts_reindex hM env other up henv rho I mul w top selection r labelSet germGroup (env oldD)).mpr hCount
  obtain ⟨f,tau,hf,hdf,hEntry,hCorrected⟩ := ForcingGermCorrectedDensity.corrected_total hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) (up oldVertex) (up codes) (up order) (up ranks) (up selection) (up group) (up r) (up rootIndex) (up rootU) (up rootA) (up rootH) (up rankBound) (up labelSet) (up tab) 0 (up oldD) (up germGroup) (up quotient) (up projection) (up reps) (up nonidentity) (up detectorDomain) (up detector) (up detectorSites) (up high) (up patternCarrier) (up patternOrder) (up selectorDomain) (up selector) (up diagrams) (up objImage) (up objects) (up arrows) (up mapImage) (up maps)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hOldD hCommon hOldLabel hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hOtherCount
  have hCorrectedOld := (corrected_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder f (env oldVertex) oldLabel tau).mp hCorrected
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hg
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  have hReverse : ForcingConditionGraphs.InverseGraph (env inv) (env g) := fun x y => (hInverse y x).symm
  obtain ⟨e,he,hde,hBackE⟩ := ForcingAssignmentInvariant.pull_refinement hp hInverse hCohen hForwardCohen hdd hf hdf
  have hBackMove := ForcingComponentMove.move_inverse hInv hReverse hMove
  obtain ⟨sigma,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hForward).1 tau
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hg hInv hInverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env g) (env inv) conj forward (env act) :=
    ⟨hp,hG,hg,hInv,hInverse,hConjPerm,hConj,hForward,hAct,hF⟩
  obtain ⟨_,_,hBound⟩ := ForcingGermCorrectedStable.label_support hM (fun j => env (rho j))
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound
  obtain ⟨newEntry,hBackTau⟩ := ForcingStableAt.transport_entry hM hData hBound hBackMove hTau hEntry
  exact ⟨e,sigma,he,hde,
    newEntry,
    env g,env inv,env act,env ac,f,env oldVertex,tau,oldLabel,
    hg,hgFix,hInv,hInverse,hAct,hCohen,hBackE,hMove,hBackTau,hOldLabel,
    (hInverse oldLabel (env label)).mpr hLabel,hCorrectedOld⟩


end PPAC.Migration.ForcingOrbitDensity
