/- Fixed OrbitAssignments.assigned_compatible_one/inj:597-630.
Keep both actual source vertices, their own orbit records, the common stronger
condition and the literal label-availability vertices. Consume existing native
Assigned extension/equality/ideal and forcedAvailability_congr. -/
import PPAC.Migration.ForcingAssignedExtension
import PPAC.Migration.ForcingAssignedEquality
import PPAC.Migration.ForcingAssignedIdeal
import PPAC.Migration.ForcingForcedAvailabilityCongruence

namespace PPAC.Migration.ForcingAssignedCompatibility
ppac_model M in_universe u
open ForcingAssigned (Assigned assigned Fields Functions Germs fields functions germs assigned_freeClosed functions_freeClosed germs_freeClosed fields_freeClosed assigned_semantics functions_semantics germs_semantics fields_semantics)
open ConstructionComponentCofinal (Chain)
open ForcingTailCodes (Entry)
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- An actual arrow transports the original orbit projection; no new field equality premise. -/
theorem projection_at_arrow (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q vertices pr source target n a : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hq : Injection D I q)
    (hVertices : ConstructionComponentCarrier.Carrier D I mul q vertices)
    (hPr : ForcingOrbitQuotient.Projection D I mul q vertices pr)
    (hArrow : ConstructionComponentCofinal.EncodedArrow D I mul q source target n)
    (hIndex : PureKuratowski.PairMember M target a pr) :
    PureKuratowski.PairMember M source a pr := by
  obtain ⟨r,i,U,s,j,V,hSource,hTarget,hSourceV,hTargetV,hArrow⟩ := hArrow
  have hCommon : ConstructionComponentCofinal.EncodedCommon D I mul q source target :=
    ⟨r,i,U,s,j,V,hSource,hTarget,hSourceV,hTargetV,
      ConstructionComponentVertices.common_of_arrow hm hTargetV hArrow⟩
  have hOrbit := ForcingOrbitQuotient.orbit_common hM hq hCommon
  have hClass := ((hPr target a).mp hIndex).2
  apply (hPr source a).mpr
  refine ⟨(hVertices source).mpr ⟨r,i,U,hSource,hSourceV⟩,?_⟩
  intro z
  exact (hClass z).trans (and_congr_right fun _ => ⟨
    fun hz => ForcingOrbitQuotient.orbit_trans hM hm hJ hq hOrbit hz,
    fun hz => ForcingOrbitQuotient.orbit_trans hM hm hJ hq (ForcingOrbitQuotient.orbit_symm hM hq hOrbit) hz⟩)

/-- LocalName.restrict keeps the literal name; range and stabilizer use existing constructors. -/
theorem entry_at_arrow (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {I G F bound mul q source target n tau : M.Carrier .set}
    (hArrow : ConstructionComponentCofinal.EncodedArrow (v 0) I mul q source target n)
    (hEntry : ForcingTailCodes.Entry v G F bound target tau) :
    ForcingTailCodes.Entry v G F bound source tau := by
  obtain ⟨r,i,U,s,j,V,hSource,hTarget,hSourceV,_,hArrow⟩ := hArrow
  obtain ⟨t,k,W,A,H,hCode,hRange,hFix,hLocal⟩ := hEntry
  obtain ⟨es,_,_⟩ := ConstructionComponentCarrier.code_injective hCode hTarget
  have hRangeS : ForcingSupportedNames.Range (v 0) s A := es ▸ hRange
  obtain ⟨B,hB⟩ := ForcingLabelSystem.exists_range hM hSourceV.1
  obtain ⟨K,hK⟩ := ForcingLabelPermutations.exists_fixing hM G B
  have hAB : ForcingPowerName.Subset A B := by
    intro z hz
    obtain ⟨x,_,hx⟩ := (hRangeS z).mp hz
    obtain ⟨_,y,hy,_,hyz⟩ := (hArrow.2.1 x z).mp hx
    exact (hB z).mpr ⟨y,hy,hyz⟩
  exact ⟨r,i,U,B,K,hSource,hB,hK,hLocal.1,ForcingSupportedNames.supported_mono hFix hK hAB hLocal.2⟩

theorem compatible_one (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab f targetOne tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector commonRoot commonIndex commonIdeal sigma projection reps detectorDomain detectorSites patternCarrier Q pr a d vertex arrows mapImage vertexLabels commonObjects oldRoot oldIndex oldIdeal rootSecond chainSecond codesSecond orderSecond ranksSecond selectionSecond rankBoundSecond labelSetSecond tabSecond rSecond germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond rootIndexSecond rootUSecond projectionSecond repsSecond detectorDomainSecond detectorSitesSecond patternCarrierSecond selectorDomainSecond selectorSecond e vertexSecond aSecond vertexLabelsSecond targetTwo oldRootSecond oldIndexSecond oldIdealSecond : Fin k) (families : Fin 16 → Fin k)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hSmall : ForcingSupportSize.Small (env w) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hGroup : ForcingTailGroup.TailGroup (env w) (env (rho 0)) (env G) (env chain) (env group))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hCommon : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hSelector : ConstructionGermConditionSelector.Selector (env w) (env (rho 0)) (env chain) (env germGroup) (env quotient) (env nonidentity) (env K) (env (rho 1)) (env B) (env zero) (env high) (env detector) (env patternOrder) (env (rho 2)) (env selectorDomain) (env selector))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hCode : ConstructionComponentCarrier.Code (env targetOne) (env commonRoot) (env commonIndex) (env commonIdeal))
    (hSigmaName : ForcingNames.IsName (env (rho 6)) (env sigma))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env Q))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env pr))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env Q) (env (families 0)))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env Q) (env (families 0)) (env (families 1)))
    (hFunctions : Functions env families (env Q))
    (hGerms : Germs (env (rho 0)) (env I) (env mul) (env q) (env (families 0)) (env (families 10)))
    (hFields : Fields env families (env a) (env root) (env chain) (env codes) (env order) (env ranks) (env selection) (env rankBound) (env labelSet) (env tab) (env r) (env germGroup) (env quotient) (env nonidentity) (env high) (env detector) (env patternOrder))
    (he : (Project.FirstOrderSemantics.reduct M).mem (env f) (env (rho 3)))
    (hde : ForcingPowerName.Subset (env d) (env f))
    (hIndex : PureKuratowski.PairMember M (env vertex) (env a) (env pr))
    (h : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env label) (env tau))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertex) (env vertexLabels))
    (hTargetObjects : PureKuratowski.PairMember M (env commonRoot) (env commonObjects) (env objects))
    (hTarget : ForcingLabelVertices.LabelVertex (env (rho 0)) (env I) (env mul) (env q) (env objects) (env maps) (env commonRoot) (env commonIndex) (env label) (env targetOne))
    (hOldCode : ConstructionComponentCarrier.Code (env vertex) (env oldRoot) (env oldIndex) (env oldIdeal))
    (hOldVertex : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) (env oldRoot) (env oldIndex) (env oldIdeal))
    (hExtension : ForcingDiagramOrder.Le (env (rho 0)) (env mul) (env commonRoot) (env oldRoot))
    (hChainSecond : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env rootSecond) (env vertices) (env chainSecond))
    (hRootSecond : ConstructionComponentCarrier.Code (env rootSecond) (env rSecond) (env rootIndexSecond) (env rootUSecond))
    (hResultSecond : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env rootSecond) (env chainSecond) (env K) (env zero) (env germGroupSecond) (env quotientSecond) (env projectionSecond) (env repsSecond) (env nonidentitySecond) (env detectorDomainSecond) (env detectorSecond) (env detectorSitesSecond) (env highSecond) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrierSecond) (env patternOrderSecond) (env selectorDomainSecond) (env selectorSecond))
    (hdeSecond : ForcingPowerName.Subset (env e) (env f))
    (hIndexSecond : PureKuratowski.PairMember M (env vertexSecond) (env aSecond) (env pr))
    (hFieldsSecond : Fields env families (env aSecond) (env rootSecond) (env chainSecond) (env codesSecond) (env orderSecond) (env ranksSecond) (env selectionSecond) (env rankBoundSecond) (env labelSetSecond) (env tabSecond) (env rSecond) (env germGroupSecond) (env quotientSecond) (env nonidentitySecond) (env highSecond) (env detectorSecond) (env patternOrderSecond))
    (hSecond : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env e) (env vertexSecond) (env label) (env sigma))
    (hRootFiberSecond : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env rootSecond) (env labelSetSecond))
    (hVertexFiberSecond : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertexSecond) (env vertexLabelsSecond))
    (hTargetSecond : ForcingLabelVertices.LabelVertex (env (rho 0)) (env I) (env mul) (env q) (env objects) (env maps) (env commonRoot) (env commonIndex) (env label) (env targetTwo))
    (hOldCodeSecond : ConstructionComponentCarrier.Code (env vertexSecond) (env oldRootSecond) (env oldIndexSecond) (env oldIdealSecond))
    (hOldVertexSecond : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) (env oldRootSecond) (env oldIndexSecond) (env oldIdealSecond))
    (hExtensionSecond : ForcingDiagramOrder.Le (env (rho 0)) (env mul) (env commonRoot) (env oldRootSecond)) :
    ForcingPrincipalFilter.EqF (ForcingProductSymmetry.orderFormula (rho 0) mul) env (env (rho 6)) (env f) (env commonRoot) (env tau) (env sigma) := by
  have hGermFirst := hGerms (env a) (env root) (env germGroup) hFields.1 hFields.2.2.2.2.2.2.2.2.2.2.1
  have hSystemFirst := ForcingLabelSystem.system_of_families hObj hObjects hMapFamily
  have hLabelFirst := ForcingAssignedLaws.assigned_label hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices diagrams objImage objects arrows mapImage maps vertexLabels d vertex label tau Q pr a families
    hm hJ hw hChain hGermFirst hDiagrams hObj hObjects hArrows hMaps hMapFamily hSystemFirst hCommon hRootFiber hVertexFiber hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields h
  have hAssignedFirst := ForcingAssignedExtension.assigned_at_extension hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices rootIndex rootU projection reps detectorDomain detectorSites patternCarrier selectorDomain selector d f vertex label tau Q pr a diagrams objImage objects arrows mapImage maps vertexLabels commonRoot commonObjects commonIndex targetOne oldRoot oldIndex oldIdeal families
    hm hp hChain hRoot hK hResult he hde hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields h hDiagrams hObj hObjects hArrows hMaps hMapFamily hCommon hRootFiber hVertexFiber hTargetObjects hTarget hOldCode hOldVertex hExtension
  obtain ⟨nFirst,hArrowFirst⟩ := ForcingLabelVertices.labelVertex_arrow hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hTargetObjects hTarget hOldCode hOldVertex hVertexFiber hLabelFirst hExtension
  have hIndexFirst := projection_at_arrow hM hm hJ hq hVertices hProjection hArrowFirst hIndex
  have hAssignedSecond := ForcingAssignedExtension.assigned_at_extension hM env rho I G F mul q bound labels E rootSecond w chainSecond codesSecond orderSecond ranksSecond selectionSecond top rankBoundSecond labelSetSecond tabSecond rSecond K B zero germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond one vertices rootIndexSecond rootUSecond projectionSecond repsSecond detectorDomainSecond detectorSitesSecond patternCarrierSecond selectorDomainSecond selectorSecond e f vertexSecond label sigma Q pr aSecond diagrams objImage objects arrows mapImage maps vertexLabelsSecond commonRoot commonObjects commonIndex targetTwo oldRootSecond oldIndexSecond oldIdealSecond families
    hm hp hChainSecond hRootSecond hK hResultSecond he hdeSecond hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexSecond hFieldsSecond hSecond hDiagrams hObj hObjects hArrows hMaps hMapFamily hCommon hRootFiberSecond hVertexFiberSecond hTargetObjects hTargetSecond hOldCodeSecond hOldVertexSecond hExtensionSecond
  have hVertexEq := ForcingLabelVertices.labelVertex_unique hM hTarget hTargetSecond
  have hSecondAt : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env f) (env targetOne) (env label) (env sigma) := by
    simpa only [hVertexEq] using hAssignedSecond
  have hCompare := ForcingAssignedEquality.assigned_eq_iff hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab f targetOne tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector commonRoot commonIndex commonIdeal label sigma projection reps detectorDomain detectorSites patternCarrier Q pr a families
    hK hResult hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hRange hHq hE hChain hCarrier hGroup hRoot hFamily hType hDiagrams hObj hObjects hCommon hRootFiber hSelector hOrder hRanks hTable hCode hSigmaName hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexFirst hFields hAssignedFirst hSecondAt
  exact hCompare.mpr rfl

theorem compatible_inj (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab f targetOne tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector commonRoot commonIndex commonIdeal otherLabel sigma projection reps detectorDomain detectorSites patternCarrier Q pr a d vertex arrows mapImage vertexLabels commonObjects oldRoot oldIndex oldIdeal rootSecond chainSecond codesSecond orderSecond ranksSecond selectionSecond rankBoundSecond labelSetSecond tabSecond rSecond germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond rootIndexSecond rootUSecond projectionSecond repsSecond detectorDomainSecond detectorSitesSecond patternCarrierSecond selectorDomainSecond selectorSecond e vertexSecond aSecond vertexLabelsSecond targetTwo oldRootSecond oldIndexSecond oldIdealSecond commonIdealSecond : Fin k) (families : Fin 16 → Fin k)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hSmall : ForcingSupportSize.Small (env w) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hGroup : ForcingTailGroup.TailGroup (env w) (env (rho 0)) (env G) (env chain) (env group))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hCommon : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hSelector : ConstructionGermConditionSelector.Selector (env w) (env (rho 0)) (env chain) (env germGroup) (env quotient) (env nonidentity) (env K) (env (rho 1)) (env B) (env zero) (env high) (env detector) (env patternOrder) (env (rho 2)) (env selectorDomain) (env selector))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hCode : ConstructionComponentCarrier.Code (env targetOne) (env commonRoot) (env commonIndex) (env commonIdeal))
    (hSigmaName : ForcingNames.IsName (env (rho 6)) (env sigma))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env Q))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env pr))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env Q) (env (families 0)))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env Q) (env (families 0)) (env (families 1)))
    (hFunctions : Functions env families (env Q))
    (hGerms : Germs (env (rho 0)) (env I) (env mul) (env q) (env (families 0)) (env (families 10)))
    (hFields : Fields env families (env a) (env root) (env chain) (env codes) (env order) (env ranks) (env selection) (env rankBound) (env labelSet) (env tab) (env r) (env germGroup) (env quotient) (env nonidentity) (env high) (env detector) (env patternOrder))
    (he : (Project.FirstOrderSemantics.reduct M).mem (env f) (env (rho 3)))
    (hde : ForcingPowerName.Subset (env d) (env f))
    (hIndex : PureKuratowski.PairMember M (env vertex) (env a) (env pr))
    (h : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env label) (env tau))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertex) (env vertexLabels))
    (hTargetObjects : PureKuratowski.PairMember M (env commonRoot) (env commonObjects) (env objects))
    (hTarget : ForcingLabelVertices.LabelVertex (env (rho 0)) (env I) (env mul) (env q) (env objects) (env maps) (env commonRoot) (env commonIndex) (env label) (env targetOne))
    (hOldCode : ConstructionComponentCarrier.Code (env vertex) (env oldRoot) (env oldIndex) (env oldIdeal))
    (hOldVertex : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) (env oldRoot) (env oldIndex) (env oldIdeal))
    (hExtension : ForcingDiagramOrder.Le (env (rho 0)) (env mul) (env commonRoot) (env oldRoot))
    (hChainSecond : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env rootSecond) (env vertices) (env chainSecond))
    (hRootSecond : ConstructionComponentCarrier.Code (env rootSecond) (env rSecond) (env rootIndexSecond) (env rootUSecond))
    (hResultSecond : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env rootSecond) (env chainSecond) (env K) (env zero) (env germGroupSecond) (env quotientSecond) (env projectionSecond) (env repsSecond) (env nonidentitySecond) (env detectorDomainSecond) (env detectorSecond) (env detectorSitesSecond) (env highSecond) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrierSecond) (env patternOrderSecond) (env selectorDomainSecond) (env selectorSecond))
    (hdeSecond : ForcingPowerName.Subset (env e) (env f))
    (hIndexSecond : PureKuratowski.PairMember M (env vertexSecond) (env aSecond) (env pr))
    (hFieldsSecond : Fields env families (env aSecond) (env rootSecond) (env chainSecond) (env codesSecond) (env orderSecond) (env ranksSecond) (env selectionSecond) (env rankBoundSecond) (env labelSetSecond) (env tabSecond) (env rSecond) (env germGroupSecond) (env quotientSecond) (env nonidentitySecond) (env highSecond) (env detectorSecond) (env patternOrderSecond))
    (hSecond : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env e) (env vertexSecond) (env otherLabel) (env sigma))
    (hRootFiberSecond : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env rootSecond) (env labelSetSecond))
    (hVertexFiberSecond : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env vertexSecond) (env vertexLabelsSecond))
    (hTargetSecond : ForcingLabelVertices.LabelVertex (env (rho 0)) (env I) (env mul) (env q) (env objects) (env maps) (env commonRoot) (env commonIndex) (env otherLabel) (env targetTwo))
    (hOldCodeSecond : ConstructionComponentCarrier.Code (env vertexSecond) (env oldRootSecond) (env oldIndexSecond) (env oldIdealSecond))
    (hOldVertexSecond : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) (env oldRootSecond) (env oldIndexSecond) (env oldIdealSecond))
    (hExtensionSecond : ForcingDiagramOrder.Le (env (rho 0)) (env mul) (env commonRoot) (env oldRootSecond))
    (hqIdealFirst : Injection (env (rho 0)) (env I) (env q))
    (hChainIdealFirst : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hChainIdealSecond : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env rootSecond) (env vertices) (env chainSecond))
    (hCarrierIdealSecond : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chainSecond) (env codesSecond))
    (hVertexCode : ConstructionComponentCarrier.Code (env targetTwo) (env commonRoot) (env commonIndex) (env commonIdealSecond))
    (hOriginalEntryFirst : ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) (env tau))
    (hOriginalEntrySecond : ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertexSecond) (env sigma))
    (hEq : ForcingPrincipalFilter.EqF (ForcingProductSymmetry.orderFormula (rho 0) mul) env (env (rho 6)) (env f) (env commonRoot) (env tau) (env sigma)) :
    env label = env otherLabel := by
  have hGermFirst := hGerms (env a) (env root) (env germGroup) hFields.1 hFields.2.2.2.2.2.2.2.2.2.2.1
  have hSystemFirst := ForcingLabelSystem.system_of_families hObj hObjects hMapFamily
  have hLabelFirst := ForcingAssignedLaws.assigned_label hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices diagrams objImage objects arrows mapImage maps vertexLabels d vertex label tau Q pr a families
    hm hJ hw hChain hGermFirst hDiagrams hObj hObjects hArrows hMaps hMapFamily hSystemFirst hCommon hRootFiber hVertexFiber hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields h
  have hAssignedFirst := ForcingAssignedExtension.assigned_at_extension hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices rootIndex rootU projection reps detectorDomain detectorSites patternCarrier selectorDomain selector d f vertex label tau Q pr a diagrams objImage objects arrows mapImage maps vertexLabels commonRoot commonObjects commonIndex targetOne oldRoot oldIndex oldIdeal families
    hm hp hChain hRoot hK hResult he hde hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields h hDiagrams hObj hObjects hArrows hMaps hMapFamily hCommon hRootFiber hVertexFiber hTargetObjects hTarget hOldCode hOldVertex hExtension
  obtain ⟨nFirst,hArrowFirst⟩ := ForcingLabelVertices.labelVertex_arrow hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hTargetObjects hTarget hOldCode hOldVertex hVertexFiber hLabelFirst hExtension
  have hIndexFirst := projection_at_arrow hM hm hJ hq hVertices hProjection hArrowFirst hIndex
  have hGermSecond := hGerms (env aSecond) (env rootSecond) (env germGroupSecond) hFieldsSecond.1 hFieldsSecond.2.2.2.2.2.2.2.2.2.2.1
  have hSystemSecond := ForcingLabelSystem.system_of_families hObj hObjects hMapFamily
  have hLabelSecond := ForcingAssignedLaws.assigned_label hM env rho I G F mul q bound labels E rootSecond w chainSecond codesSecond orderSecond ranksSecond selectionSecond top rankBoundSecond labelSetSecond tabSecond rSecond K B zero germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond one vertices diagrams objImage objects arrows mapImage maps vertexLabelsSecond e vertexSecond otherLabel sigma Q pr aSecond families
    hm hJ hw hChainSecond hGermSecond hDiagrams hObj hObjects hArrows hMaps hMapFamily hSystemSecond hCommon hRootFiberSecond hVertexFiberSecond hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexSecond hFieldsSecond hSecond
  have hAssignedSecond := ForcingAssignedExtension.assigned_at_extension hM env rho I G F mul q bound labels E rootSecond w chainSecond codesSecond orderSecond ranksSecond selectionSecond top rankBoundSecond labelSetSecond tabSecond rSecond K B zero germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond one vertices rootIndexSecond rootUSecond projectionSecond repsSecond detectorDomainSecond detectorSitesSecond patternCarrierSecond selectorDomainSecond selectorSecond e f vertexSecond otherLabel sigma Q pr aSecond diagrams objImage objects arrows mapImage maps vertexLabelsSecond commonRoot commonObjects commonIndex targetTwo oldRootSecond oldIndexSecond oldIdealSecond families
    hm hp hChainSecond hRootSecond hK hResultSecond he hdeSecond hJ hw hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexSecond hFieldsSecond hSecond hDiagrams hObj hObjects hArrows hMaps hMapFamily hCommon hRootFiberSecond hVertexFiberSecond hTargetObjects hTargetSecond hOldCodeSecond hOldVertexSecond hExtensionSecond
  obtain ⟨nSecond,hArrowSecond⟩ := ForcingLabelVertices.labelVertex_arrow hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hTargetObjects hTargetSecond hOldCodeSecond hOldVertexSecond hVertexFiberSecond hLabelSecond hExtensionSecond
  have hIndexSecond := projection_at_arrow hM hm hJ hq hVertices hProjection hArrowSecond hIndexSecond
  have hEntryFirst := entry_at_arrow hM hArrowFirst hOriginalEntryFirst
  have hIdealFirst := ForcingAssignedIdeal.assigned_ideal hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q A Hq zero root vertices chain names targetOne f tau codes order ranks selection rankBound labelSet tab r label germGroup quotient nonidentity high detector patternOrder Q pr a commonRoot commonIndex commonIdeal families
    hw hMu hI hSmallD hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hqIdealFirst hRange hHq hE hChainIdealFirst hCarrier hEntryFirst hGermFirst hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexFirst hFields hAssignedFirst hCode he
  have hEntrySecond := entry_at_arrow hM hArrowSecond hOriginalEntrySecond
  have hIdealSecond := ForcingAssignedIdeal.assigned_ideal hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q A Hq zero rootSecond vertices chainSecond names targetTwo f sigma codesSecond orderSecond ranksSecond selectionSecond rankBoundSecond labelSetSecond tabSecond rSecond otherLabel germGroupSecond quotientSecond nonidentitySecond highSecond detectorSecond patternOrderSecond Q pr aSecond commonRoot commonIndex commonIdealSecond families
    hw hMu hI hSmallD hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hqIdealFirst hRange hHq hE hChainIdealSecond hCarrierIdealSecond hEntrySecond hGermSecond hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexSecond hFieldsSecond hAssignedSecond hVertexCode he
  have hCommonInjection : Injection (env (rho 0)) (env I) (env commonRoot) := by
    obtain ⟨_,_,hv,_⟩ := hTarget
    exact hv.1
  have hIdeals := ForcingForcedAvailabilityCongruence.carrier_congr hM env rho I K B w mul one G F bound f commonRoot tau sigma commonIndex commonIdeal commonIdealSecond hm hp he hCommonInjection hEq hIdealFirst hIdealSecond
  have hVertexEq := ConstructionComponentCarrier.code_unique hM (hIdeals ▸ hCode) hVertexCode
  have hSecondAt : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env f) (env targetOne) (env otherLabel) (env sigma) := by
    simpa only [hVertexEq] using hAssignedSecond
  have hCompare := ForcingAssignedEquality.assigned_eq_iff hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names codes order group r rootIndex rootU ranks selection rankBound labelSet tab f targetOne tau label diagrams objImage objects maps germGroup quotient nonidentity high detector patternOrder selectorDomain selector commonRoot commonIndex commonIdeal otherLabel sigma projection reps detectorDomain detectorSites patternCarrier Q pr a families
    hK hResult hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hRange hHq hE hChain hCarrier hGroup hRoot hFamily hType hDiagrams hObj hObjects hCommon hRootFiber hSelector hOrder hRanks hTable hCode hSigmaName hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexFirst hFields hAssignedFirst hSecondAt
  exact hCompare.mp hEq

end PPAC.Migration.ForcingAssignedCompatibility
