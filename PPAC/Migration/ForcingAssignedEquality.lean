/- Fixed OrbitAssignments.assigned_eq_iff:457-467.
Canonicalize both actual Assigned witnesses at the same vertex projection, using
the same whole-orbit parameter functions, then consume orbitAssignment_eq_iff. -/
import PPAC.Migration.ForcingAssigned
import PPAC.Migration.ForcingOrbitEquality

namespace PPAC.Migration.ForcingAssignedEquality
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingComponentFibers (VertexFiber)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open ForcingAssigned (Assigned assigned Fields Functions Germs fields functions germs)

model_theorem assigned_eq_iff ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab d vertex tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector localRoot index U otherLabel sigma projection reps detectorDomain detectorSites patternCarrier Q pr a : Fin k) (families : Fin 16 → Fin k)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    ⟪diagramActionAndFilter⟫
    ⟪omegaAndHartogsCardinal⟫
    ⟪smallDiagramAndOmega⟫
    ⟪mergersAndRows⟫
    ⟪boundedLabels⟫
    ⟪supportedChainSelector⟫
    (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hCode : ConstructionComponentCarrier.Code (env vertex) (env localRoot) (env index) (env U))
    (hSigmaName : ForcingNames.IsName (env (rho 6)) (env sigma))
    ⟪orbitRepresentatives⟫
    (hFunctions : Functions env families (env Q))
    (hGerms : Germs (env (rho 0)) (env I) (env mul) (env q) (env (families 0)) (env (families 10)))
    (hIndex : PureKuratowski.PairMember M (env vertex) (env a) (env pr))
    (hFields : Fields env families (env a) (env root) (env chain) (env codes) (env order) (env ranks) (env selection) (env rankBound) (env labelSet) (env tab) (env r) (env germGroup) (env quotient) (env nonidentity) (env high) (env detector) (env patternOrder))
    (hA : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env label) (env tau))
    (hB : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env otherLabel) (env sigma)) :
    ForcingPrincipalFilter.EqF (ForcingProductSymmetry.orderFormula (rho 0) mul) env (env (rho 6)) (env d) (env localRoot) (env tau) (env sigma) ↔ env label = env otherLabel := by
  have hFirst := (ForcingAssigned.assigned_iff_at hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices Q pr a d vertex label tau families hm hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields).mp hA
  have hSecond := (ForcingAssigned.assigned_iff_at hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices Q pr a d vertex otherLabel sigma families hm hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields).mp hB
  exact ForcingOrbitEquality.orbitAssignment_eq_iff hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab d vertex tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector localRoot index U otherLabel sigma projection reps detectorDomain detectorSites patternCarrier
    hK hResult hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hRange hHq hE hChain hCarrier hGroup hRoot hFamily hType hDiagrams hObj hObjects hCommon hRootFiber hSelector hOrder hRanks hTable hCode hSigmaName hFirst hSecond


end PPAC.Migration.ForcingAssignedEquality
