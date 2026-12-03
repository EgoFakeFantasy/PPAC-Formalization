/- Fixed OrbitAssignments.assigned_total:471-489 and assigned_onto:491-508.
Consume density on the same actual chosen representative chain, then introduce
the single Assigned predicate using the same fixed per-orbit function values.
The existence of the complete auxiliary function family remains an assembly input. -/
import PPAC.Migration.ForcingAssigned

namespace PPAC.Migration.ForcingAssignedDensity
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ForcingProductSymmetry (orderFormula)
open ForcingStableAt (StableAt stableAt)
open ForcingOrbitCounts (RootCounts rootCounts)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open ForcingAssigned (Assigned assigned Fields fields assigned_intro)

model_theorem assigned_total ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps vertexLabels orbitQuotient orbitProjection orbitIndex : Fin k) (families : Fin 16 → Fin k)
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
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env orbitQuotient) (env (families 0)))
    (hVertexIndex : PureKuratowski.PairMember M (env vertex) (env orbitIndex) (env orbitProjection))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env orbitQuotient) (env (families 0)) (env (families 1)))
    (hFields : Fields env families (env orbitIndex) (env root) (env chain) (env codes) (env order) (env ranks) (env selection) (env rankBound) (env labelSet) (env tab) (env r) (env germGroup) (env quotient) (env nonidentity) (env high) (env detector) (env patternOrder))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertex) (env vertexLabels)) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      Assigned hM env rho I G F mul q bound labels E w top K B zero orbitQuotient families e (env vertex) (env label) tau := by
  obtain ⟨e,tau,he,hde,hEntry,hOrbit⟩ := ForcingOrbitRepresentativeDensity.representative_total hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps vertexLabels orbitQuotient orbitProjection (families 0) orbitIndex (families 1)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hCarrier hRoot hRootA hRootH hIncl hOrder hRanks hSelection hFamily hType hRank hTable hd hj hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hCount hQuotient hProjection hReps hFields.1 hVertexIndex hChains hFields.2.1 hVertexFiber
  exact ⟨e,tau,he,hde,hEntry,assigned_intro hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder orbitQuotient orbitIndex families e (env vertex) (env label) tau
    (ForcingConditionGraphs.function_input hReps.1.1 hFields.1) hFields hOrbit⟩




model_theorem assigned_onto ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab tau d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps orbitQuotient orbitProjection orbitIndex : Fin k) (families : Fin 16 → Fin k)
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
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env orbitQuotient) (env (families 0)))
    (hVertexIndex : PureKuratowski.PairMember M (env vertex) (env orbitIndex) (env orbitProjection))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env orbitQuotient) (env (families 0)) (env (families 1)))
    (hFields : Fields env families (env orbitIndex) (env root) (env chain) (env codes) (env order) (env ranks) (env selection) (env rankBound) (env labelSet) (env tab) (env r) (env germGroup) (env quotient) (env nonidentity) (env high) (env detector) (env patternOrder))
    (hStable : StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau)) :
    ∃ e label, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧ (Project.FirstOrderSemantics.reduct M).mem label (env I) ∧
      Assigned hM env rho I G F mul q bound labels E w top K B zero orbitQuotient families e (env vertex) label (env tau) := by
  obtain ⟨e,label,he,hde,hLabel,hOrbit⟩ := ForcingOrbitRepresentativeDensity.representative_onto hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab tau d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps orbitQuotient orbitProjection (families 0) orbitIndex (families 1)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hNames hVertices hCarrier hRoot hRootA hRootH hIncl hOrder hRanks hSelection hFamily hType hRank hTable hd hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hFibers hRootFiber hCount hQuotient hProjection hReps hFields.1 hVertexIndex hChains hFields.2.1 hStable
  exact ⟨e,label,he,hde,hLabel,assigned_intro hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder orbitQuotient orbitIndex families e (env vertex) label (env tau)
    (ForcingConditionGraphs.function_input hReps.1.1 hFields.1) hFields hOrbit⟩


end PPAC.Migration.ForcingAssignedDensity
