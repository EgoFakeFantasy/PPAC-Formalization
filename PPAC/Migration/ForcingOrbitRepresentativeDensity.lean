/- Fixed OrbitAssignments.assigned_total:479-489 and assigned_onto:498-508.
Use the actual quotient projection, the same representative and the same whole
orbit-chain function. All action witnesses are constructed internally; the exact
source full-root count premise discharges the nested inverse counts. -/
import PPAC.Migration.ForcingOrbitCounts
import PPAC.Migration.ForcingOrbitOnto
import PPAC.Migration.ForcingOrbitChains

namespace PPAC.Migration.ForcingOrbitRepresentativeDensity
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ForcingProductSymmetry (orderFormula)
open ForcingStableAt (StableAt stableAt)
open ForcingOrbitAssignment (OrbitAssignment orbitAssignment)
open ForcingOrbitCounts (RootCounts rootCounts)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

model_theorem orbitAssignment_reindex (hM : FirstOrder.Theory.Models M nativeZF) ⟪assignmentReindexing⟫
    (I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder : Fin k) (d vertex label tau : M.Carrier .set) :
    OrbitAssignment hM other (fun j => base (rho j)) (base I) (base G) (base F) (base mul) (base q) (base bound) (base labels) (base E) (base root) (base w) (base chain) (base codes) (base order) (base ranks) (base selection) (base top) (base rankBound) (base labelSet) (base tab) (base r) (base K) (base B) (base zero) (base germGroup) (base quotient) (base nonidentity) (base high) (base detector) (base patternOrder) d vertex label tau ↔
    OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder d vertex label tau := by
  simp only [OrbitAssignment,ForcingOrbitAssignment.corrected_reindex hM env other base he,
    he]

model_theorem representative_total ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps vertexLabels orbitQuotient orbitProjection orbitReps orbitIndex orbitChains : Fin k)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    ⟪rankedRootCodes⟫
    (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))
    (hj : (Project.FirstOrderSemantics.reduct M).mem (env label) (env vertexLabels))
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    ⟪diagramFibers⟫
    (hCount : RootCounts hM env rho I mul q w top selection r labelSet (env d))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitQuotient))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitProjection))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env orbitQuotient) (env orbitReps))
    (hRep : PureKuratowski.PairMember M (env orbitIndex) (env root) (env orbitReps))
    (hVertexIndex : PureKuratowski.PairMember M (env vertex) (env orbitIndex) (env orbitProjection))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env orbitQuotient) (env orbitReps) (env orbitChains))
    (hChainValue : PureKuratowski.PairMember M (env orbitIndex) (env chain) (env orbitChains))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertex) (env vertexLabels)) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) (env label) tau := by
  obtain ⟨chosenRoot,hChosenRoot,hChosenChain⟩ := hChains.2 (env orbitIndex) (env chain) hChainValue
  have hRootEq := ForcingConditionGraphs.function_unique hReps.1.1 hChosenRoot hRep
  have hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain) := hRootEq ▸ hChosenChain
  have hRoundTrip := ForcingOrbitRepresentatives.representative_roundtrip hM hm hJ hq hVertices hQuotient hProjection hReps
  have hLaws := ForcingOrbitQuotient.quotient_laws hM hm hJ hq hVertices hProjection
  have hOrbit := (hLaws (env root) (env vertex) (env orbitIndex) (env orbitIndex) (hRoundTrip _ _ hRep) hVertexIndex).1.mp rfl
  obtain ⟨g,oldVertex,hg,hgFix,hMove,hCommon⟩ := hOrbit
  obtain ⟨outer,hOuter,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hg
  have hOuterFix := ForcingDiagramCarrier.reverse hg hq hInverse hgFix
  have hReverse : ForcingConditionGraphs.InverseGraph outer g := fun x y => (hInverse y x).symm
  obtain ⟨act,hAct⟩ := ForcingProductFamily.exists_action hM hp hg
  obtain ⟨ac,hCohen⟩ := ForcingLocalTransport.part_of_action hAct
  obtain ⟨oldD,hdd,_⟩ := (ForcingLocalTransport.part_permutation hCohen).1.1.2 (env d) ((hp.2.2.1 (env d)).mpr hd)
  let other : Fin (k+6) → M.Carrier .set := Fin.cases outer (Fin.cases g (Fin.cases act (Fin.cases ac (Fin.cases oldD (Fin.cases oldVertex env)))))
  let up : Fin k → Fin (k+6) := fun i => i.succ.succ.succ.succ.succ.succ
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
  have hRootCount := (ForcingOrbitCounts.rootCounts_reindex hM env other up henv rho I mul q w top selection r labelSet (env d)).mpr hCount
  have hInverseCounts := ForcingOrbitCounts.inverseCounts_of_rootCounts hM other (fun j => up (rho j)) (up I) (up K) (up B) (up mul) (up q) (up w) (up top) (up selection) (up r) (up labelSet) (up root) (up germGroup) 1 3 (up d) 4 hp hq hResult.1.1 hg hgFix hCohen hdd hRootCount
  obtain ⟨e,tau,he,hde,hEntry,hAssignment⟩ := ForcingOrbitDensity.orbitAssignment_total_at hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) (up vertex) (up codes) (up order) (up ranks) (up selection) (up group) (up r) (up rootIndex) (up rootU) (up rootA) (up rootH) (up rankBound) (up labelSet) (up tab) (up label) (up d) (up germGroup) (up quotient) (up projection) (up reps) (up nonidentity) (up detectorDomain) (up detector) (up detectorSites) (up high) (up patternCarrier) (up patternOrder) (up selectorDomain) (up selector) (up diagrams) (up objImage) (up objects) (up arrows) (up mapImage) (up maps) 0 1 2 3 4 5 (up vertexLabels)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hd hCommon hj hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hInverseCounts hOuter hOuterFix hg hReverse hAct hCohen hdd hMove hVertexFiber
  exact ⟨e,tau,he,hde,hEntry,(orbitAssignment_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) (env label) tau).mp hAssignment⟩


model_theorem representative_onto ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab tau d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps orbitQuotient orbitProjection orbitReps orbitIndex orbitChains : Fin k)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    ⟪rankedRootCodes⟫
    (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    ⟪diagramFibers⟫
    (hCount : RootCounts hM env rho I mul q w top selection r labelSet (env d))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitQuotient))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitProjection))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env orbitQuotient) (env orbitReps))
    (hRep : PureKuratowski.PairMember M (env orbitIndex) (env root) (env orbitReps))
    (hVertexIndex : PureKuratowski.PairMember M (env vertex) (env orbitIndex) (env orbitProjection))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env orbitQuotient) (env orbitReps) (env orbitChains))
    (hChainValue : PureKuratowski.PairMember M (env orbitIndex) (env chain) (env orbitChains))
    (hStable : StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau)) :
    ∃ e label, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧ (Project.FirstOrderSemantics.reduct M).mem label (env I) ∧
      OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) label (env tau) := by
  obtain ⟨chosenRoot,hChosenRoot,hChosenChain⟩ := hChains.2 (env orbitIndex) (env chain) hChainValue
  have hRootEq := ForcingConditionGraphs.function_unique hReps.1.1 hChosenRoot hRep
  have hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain) := hRootEq ▸ hChosenChain
  have hRoundTrip := ForcingOrbitRepresentatives.representative_roundtrip hM hm hJ hq hVertices hQuotient hProjection hReps
  have hLaws := ForcingOrbitQuotient.quotient_laws hM hm hJ hq hVertices hProjection
  have hOrbit := (hLaws (env root) (env vertex) (env orbitIndex) (env orbitIndex) (hRoundTrip _ _ hRep) hVertexIndex).1.mp rfl
  obtain ⟨g,oldVertex,hg,hgFix,hMove,hCommon⟩ := hOrbit
  obtain ⟨outer,hOuter,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hg
  have hOuterFix := ForcingDiagramCarrier.reverse hg hq hInverse hgFix
  have hReverse : ForcingConditionGraphs.InverseGraph outer g := fun x y => (hInverse y x).symm
  obtain ⟨act,hAct⟩ := ForcingProductFamily.exists_action hM hp hg
  obtain ⟨ac,hCohen⟩ := ForcingLocalTransport.part_of_action hAct
  obtain ⟨oldD,hdd,_⟩ := (ForcingLocalTransport.part_permutation hCohen).1.1.2 (env d) ((hp.2.2.1 (env d)).mpr hd)
  let other : Fin (k+6) → M.Carrier .set := Fin.cases outer (Fin.cases g (Fin.cases act (Fin.cases ac (Fin.cases oldD (Fin.cases oldVertex env)))))
  let up : Fin k → Fin (k+6) := fun i => i.succ.succ.succ.succ.succ.succ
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
  have hRootCount := (ForcingOrbitCounts.rootCounts_reindex hM env other up henv rho I mul q w top selection r labelSet (env d)).mpr hCount
  have hInverseCounts := ForcingOrbitCounts.inverseCounts_of_rootCounts hM other (fun j => up (rho j)) (up I) (up K) (up B) (up mul) (up q) (up w) (up top) (up selection) (up r) (up labelSet) (up root) (up germGroup) 1 3 (up d) 4 hp hq hResult.1.1 hg hgFix hCohen hdd hRootCount
  have hStableInput := (ForcingGermCorrectedStable.stable_reindex env other up henv rho G F mul bound labels E (env d) (env vertex) (env tau)).mpr hStable
  obtain ⟨e,label,he,hde,hLabel,hAssignment⟩ := ForcingOrbitOnto.orbitAssignment_onto_at hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) (up vertex) (up codes) (up order) (up ranks) (up selection) (up group) (up r) (up rootIndex) (up rootU) (up rootA) (up rootH) (up rankBound) (up labelSet) (up tab) (up tau) (up d) (up germGroup) (up quotient) (up projection) (up reps) (up nonidentity) (up detectorDomain) (up detector) (up detectorSites) (up high) (up patternCarrier) (up patternOrder) (up selectorDomain) (up selector) (up diagrams) (up objImage) (up objects) (up arrows) (up mapImage) (up maps) 0 1 2 3 4 5
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hNames hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hd hCommon hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hInverseCounts hOuter hOuterFix hg hReverse hAct hCohen hdd hMove hStableInput
  exact ⟨e,label,he,hde,hLabel,(orbitAssignment_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) label (env tau)).mp hAssignment⟩


end PPAC.Migration.ForcingOrbitRepresentativeDensity
