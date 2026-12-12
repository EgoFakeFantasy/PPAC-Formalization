import PPAC.Migration.ForcingAssignedCompatibility
import PPAC.Migration.ForcingAssignedParameters
import PPAC.Migration.ForcingAssignedGraph

namespace PPAC.Migration.ForcingAssignedRecordCompatibility
ppac_model M in_universe u
open ForcingAssigned (Assigned Fields Functions Germs)
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ForcingMapConditions (MapRel)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-- Read both orbit records once. Equal labels force equivalent assigned names;
conversely, equivalence recovers equal labels when the first tail entry is supplied. -/
model_theorem compatible_from_records ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records : Fin k) (families : Fin 16 → Fin k)
    (d vertex label tau e vertexSecond sigma f commonRoot oldRoot oldIndex oldIdeal oldRootSecond oldIndexSecond oldIdealSecond otherLabel : M.Carrier .set)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    ⟪diagramActionAndFilter⟫
    ⟪omegaAndHartogsCardinal⟫
    ⟪smallDiagramAndOmega⟫
    ⟪mergersAndRows⟫
    ⟪boundedLabels⟫
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    ⟪supportedRange⟫
    ⟪ForcingAssignmentCovariance.diagramFibers⟫
    ⟪orbitRepresentatives⟫
    (he : (Project.FirstOrderSemantics.reduct M).mem f (env (rho 3)))
    (hde : ForcingPowerName.Subset d f)
    (h : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families d vertex label tau)
    ⟪assignedGraphExtension⟫
    (hEntrySecond : ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertexSecond sigma) :
    (label = otherLabel → ForcingPrincipalFilter.EqF (orderFormula (rho 0) mul) env (env (rho 6)) f commonRoot tau sigma) ∧
    (ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertex tau →
      ForcingPrincipalFilter.EqF (orderFormula (rho 0) mul) env (env (rho 6)) f commonRoot tau sigma → label = otherLabel) := by
  have hFunctions : Functions env families (env Q) := ForcingAssignedParameters.functions hProjections
  have hGerms := ForcingAssignedParameters.germs hM env rho I K B w G F mul q bound labels E zero names high objects maps (families 0) (families 1) Q hRecords hProjections
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  obtain ⟨hHS,hFixed⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hSmall hLabelMap hTop hLabels
  have hBound := ForcingLocalNameTransport.bound_supported hM hp hG hHS hFixed ((ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound)
  have hv := (hVertices vertex).mpr ⟨_,_,_,hOldCode,hOldVertex⟩
  obtain ⟨a,output,ha,hIndex,hOutput,root,chain,hRootEdge,hChainEdge,hRecord⟩ :=
    ForcingOrbitQuotient.projected_record hM hQuotient hProjection hRecords hv
  obtain ⟨r,rootIndex,rootU,labelSet,codes,order,group,support,fixing,ranks,selection,rankBound,tab,germGroup,quotient,projection,reps,nonidentity,detectorDomain,detector,detectorSites,patternCarrier,patternOrder,selectorDomain,selector,packA,packB,packC,hA,hB,hC,hRecordCode,hRoot,hRootFiber,hData,hResult⟩ := hRecord
  have hFields : Fields env families a root chain codes order ranks selection rankBound labelSet tab r germGroup quotient nonidentity (env high) detector patternOrder :=
    ForcingAssignedParameters.fields_of_record hRecords.1 hOutput hProjections hA hB hC hRecordCode
  have hChain := ForcingOrbitChains.chain_at_root hChains hFunctions.1 hRootEdge hChainEdge
  obtain ⟨vertexLabels,hVertexFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj ⟨_,_,_,hOldCode,hOldVertex⟩
  have hvSecond := (hVertices vertexSecond).mpr ⟨_,_,_,hOldCodeSecond,hOldVertexSecond⟩
  obtain ⟨aSecond,outputSecond,haSecond,hIndexSecond,hOutputSecond,rootSecond,chainSecond,hRootEdgeSecond,hChainEdgeSecond,hRecordSecond⟩ :=
    ForcingOrbitQuotient.projected_record hM hQuotient hProjection hRecords hvSecond
  obtain ⟨rSecond,rootIndexSecond,rootUSecond,labelSetSecond,codesSecond,orderSecond,groupSecond,supportSecond,fixingSecond,ranksSecond,selectionSecond,rankBoundSecond,tabSecond,germGroupSecond,quotientSecond,projectionSecond,repsSecond,nonidentitySecond,detectorDomainSecond,detectorSecond,detectorSitesSecond,patternCarrierSecond,patternOrderSecond,selectorDomainSecond,selectorSecond,packASecond,packBSecond,packCSecond,hASecond,hBSecond,hCSecond,hRecordCodeSecond,hRootSecond,hRootFiberSecond,hDataSecond,hResultSecond⟩ := hRecordSecond
  have hFieldsSecond : Fields env families aSecond rootSecond chainSecond codesSecond orderSecond ranksSecond selectionSecond rankBoundSecond labelSetSecond tabSecond rSecond germGroupSecond quotientSecond nonidentitySecond (env high) detectorSecond patternOrderSecond :=
    ForcingAssignedParameters.fields_of_record hRecords.1 hOutputSecond hProjections hASecond hBSecond hCSecond hRecordCodeSecond
  have hChainSecond := ForcingOrbitChains.chain_at_root hChains hFunctions.1 hRootEdgeSecond hChainEdgeSecond
  obtain ⟨vertexLabelsSecond,hVertexFiberSecond⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj ⟨_,_,_,hOldCodeSecond,hOldVertexSecond⟩
  obtain ⟨commonObjects,hTargetObjects,_⟩ := hObj.1.2 commonRoot ((hDiagrams commonRoot).mpr hStrong)
  obtain ⟨commonIndex,hCommonIndex,hCommonSub⟩ := ForcingDiagramPoset.le_trans hm hExtension ⟨oldIndex,hOldVertex.2.2.2.1,hOldVertex.2.1⟩
  let labelEnv : Fin (k+76) → M.Carrier .set := Fin.cases a (Fin.cases root (Fin.cases chain (Fin.cases r (Fin.cases rootIndex (Fin.cases rootU (Fin.cases labelSet (Fin.cases codes (Fin.cases order (Fin.cases group (Fin.cases support (Fin.cases fixing (Fin.cases ranks (Fin.cases selection (Fin.cases rankBound (Fin.cases tab (Fin.cases germGroup (Fin.cases quotient (Fin.cases projection (Fin.cases reps (Fin.cases nonidentity (Fin.cases detectorDomain (Fin.cases detector (Fin.cases detectorSites (Fin.cases patternCarrier (Fin.cases patternOrder (Fin.cases selectorDomain (Fin.cases selector (Fin.cases vertexLabels (Fin.cases aSecond (Fin.cases rootSecond (Fin.cases chainSecond (Fin.cases rSecond (Fin.cases rootIndexSecond (Fin.cases rootUSecond (Fin.cases labelSetSecond (Fin.cases codesSecond (Fin.cases orderSecond (Fin.cases groupSecond (Fin.cases supportSecond (Fin.cases fixingSecond (Fin.cases ranksSecond (Fin.cases selectionSecond (Fin.cases rankBoundSecond (Fin.cases tabSecond (Fin.cases germGroupSecond (Fin.cases quotientSecond (Fin.cases projectionSecond (Fin.cases repsSecond (Fin.cases nonidentitySecond (Fin.cases detectorDomainSecond (Fin.cases detectorSecond (Fin.cases detectorSitesSecond (Fin.cases patternCarrierSecond (Fin.cases patternOrderSecond (Fin.cases selectorDomainSecond (Fin.cases selectorSecond (Fin.cases vertexLabelsSecond (Fin.cases commonObjects (Fin.cases commonIndex (Fin.cases d (Fin.cases vertex (Fin.cases label (Fin.cases tau (Fin.cases e (Fin.cases vertexSecond (Fin.cases sigma (Fin.cases f (Fin.cases commonRoot (Fin.cases oldRoot (Fin.cases oldIndex (Fin.cases oldIdeal (Fin.cases oldRootSecond (Fin.cases oldIndexSecond (Fin.cases oldIdealSecond (Fin.cases otherLabel (env))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  let uplabelEnv : Fin k → Fin (k+76) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have helabelEnv (i : Fin k) : labelEnv (uplabelEnv i) = env i := rfl
  have hAssignedLabel := (ForcingAssigned.assigned_reindex hM env labelEnv uplabelEnv helabelEnv rho I G F mul q bound labels E w top K B zero Q families d vertex label tau).mpr h
  have hLabel := ForcingAssignedLaws.assigned_label hM labelEnv (fun j => uplabelEnv (rho j)) (uplabelEnv I) (uplabelEnv G) (uplabelEnv F) (uplabelEnv mul) (uplabelEnv q) (uplabelEnv bound) (uplabelEnv labels) (uplabelEnv E) 1 (uplabelEnv w) 2 7 8 12 13 (uplabelEnv top) 14 6 15 3 (uplabelEnv K) (uplabelEnv B) (uplabelEnv zero) 16 17 20 (uplabelEnv high) 22 25 (uplabelEnv one) (uplabelEnv vertices) (uplabelEnv diagrams) (uplabelEnv objImage) (uplabelEnv objects) (uplabelEnv arrows) (uplabelEnv mapImage) (uplabelEnv maps) 28 60 61 62 63 (uplabelEnv Q) (uplabelEnv pr) 0 (fun j => uplabelEnv (families j))
    hm hJ hw hChain hResult.1.1 hDiagrams hObj hObjects hArrows hMaps hMapFamily (ForcingLabelSystem.system_of_families hObj hObjects hMapFamily) hCommon hRootFiber hVertexFiber hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndex hFields hAssignedLabel
  have hAssignedLabelSecond := (ForcingAssigned.assigned_reindex hM env labelEnv uplabelEnv helabelEnv rho I G F mul q bound labels E w top K B zero Q families e vertexSecond otherLabel sigma).mpr hSecond
  have hLabelSecond := ForcingAssignedLaws.assigned_label hM labelEnv (fun j => uplabelEnv (rho j)) (uplabelEnv I) (uplabelEnv G) (uplabelEnv F) (uplabelEnv mul) (uplabelEnv q) (uplabelEnv bound) (uplabelEnv labels) (uplabelEnv E) 30 (uplabelEnv w) 31 36 37 41 42 (uplabelEnv top) 43 35 44 32 (uplabelEnv K) (uplabelEnv B) (uplabelEnv zero) 45 46 49 (uplabelEnv high) 51 54 (uplabelEnv one) (uplabelEnv vertices) (uplabelEnv diagrams) (uplabelEnv objImage) (uplabelEnv objects) (uplabelEnv arrows) (uplabelEnv mapImage) (uplabelEnv maps) 57 64 65 75 66 (uplabelEnv Q) (uplabelEnv pr) 29 (fun j => uplabelEnv (families j))
    hm hJ hw hChainSecond hResultSecond.1.1 hDiagrams hObj hObjects hArrows hMaps hMapFamily (ForcingLabelSystem.system_of_families hObj hObjects hMapFamily) hCommon hRootFiberSecond hVertexFiberSecond hq hVertices hQuotient hProjection hReps hChains hFunctions hGerms hIndexSecond hFieldsSecond hAssignedLabelSecond
  have hCommonLabel := ForcingAssignedGraph.label_in_extension hObjects hVertexFiber hOldCode hTargetObjects hExtension hLabel
  obtain ⟨targetOne,targetLabels,hTarget,_,_⟩ := ForcingLabelVertices.construct hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hTargetObjects hCommonIndex hCommonSub hCommonLabel
  have hTargetCopy := hTarget
  obtain ⟨commonIdeal,hCode,_,_⟩ := hTargetCopy
  have hTarget' : ForcingLabelVertices.LabelVertex (env (rho 0)) (env I) (env mul) (env q) (env objects) (env maps) commonRoot commonIndex label targetOne := hTarget
  have hCommonLabelSecond := ForcingAssignedGraph.label_in_extension hObjects hVertexFiberSecond hOldCodeSecond hTargetObjects hExtensionSecond hLabelSecond
  obtain ⟨targetTwo,targetLabelsSecond,hTargetSecond,_,_⟩ := ForcingLabelVertices.construct hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hTargetObjects hCommonIndex hCommonSub hCommonLabelSecond
  have hTargetCopySecond := hTargetSecond
  obtain ⟨commonIdealSecond,hCodeSecond,_,_⟩ := hTargetCopySecond
  let other : Fin (k+80) → M.Carrier .set := Fin.cases a (Fin.cases root (Fin.cases chain (Fin.cases r (Fin.cases rootIndex (Fin.cases rootU (Fin.cases labelSet (Fin.cases codes (Fin.cases order (Fin.cases group (Fin.cases support (Fin.cases fixing (Fin.cases ranks (Fin.cases selection (Fin.cases rankBound (Fin.cases tab (Fin.cases germGroup (Fin.cases quotient (Fin.cases projection (Fin.cases reps (Fin.cases nonidentity (Fin.cases detectorDomain (Fin.cases detector (Fin.cases detectorSites (Fin.cases patternCarrier (Fin.cases patternOrder (Fin.cases selectorDomain (Fin.cases selector (Fin.cases vertexLabels (Fin.cases aSecond (Fin.cases rootSecond (Fin.cases chainSecond (Fin.cases rSecond (Fin.cases rootIndexSecond (Fin.cases rootUSecond (Fin.cases labelSetSecond (Fin.cases codesSecond (Fin.cases orderSecond (Fin.cases groupSecond (Fin.cases supportSecond (Fin.cases fixingSecond (Fin.cases ranksSecond (Fin.cases selectionSecond (Fin.cases rankBoundSecond (Fin.cases tabSecond (Fin.cases germGroupSecond (Fin.cases quotientSecond (Fin.cases projectionSecond (Fin.cases repsSecond (Fin.cases nonidentitySecond (Fin.cases detectorDomainSecond (Fin.cases detectorSecond (Fin.cases detectorSitesSecond (Fin.cases patternCarrierSecond (Fin.cases patternOrderSecond (Fin.cases selectorDomainSecond (Fin.cases selectorSecond (Fin.cases vertexLabelsSecond (Fin.cases commonObjects (Fin.cases commonIndex (Fin.cases targetOne (Fin.cases commonIdeal (Fin.cases d (Fin.cases vertex (Fin.cases label (Fin.cases tau (Fin.cases e (Fin.cases vertexSecond (Fin.cases sigma (Fin.cases f (Fin.cases commonRoot (Fin.cases oldRoot (Fin.cases oldIndex (Fin.cases oldIdeal (Fin.cases oldRootSecond (Fin.cases oldIndexSecond (Fin.cases oldIdealSecond (Fin.cases otherLabel (Fin.cases targetTwo (Fin.cases commonIdealSecond (env))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  let upother : Fin k → Fin (k+80) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have heother (i : Fin k) : other (upother i) = env i := rfl
  have hAssigned := (ForcingAssigned.assigned_reindex hM env other upother heother rho I G F mul q bound labels E w top K B zero Q families d vertex label tau).mpr h
  have hAssignedSecond := (ForcingAssigned.assigned_reindex hM env other upother heother rho I G F mul q bound labels E w top K B zero Q families e vertexSecond otherLabel sigma).mpr hSecond
  obtain ⟨hCarrier,hOrder,hGroup,_,_,_,_,_,_,_,hRanks,_,hFamily,hType,_,hTable⟩ := hData
  let rankEnv : Fin (k+8) → M.Carrier .set := Fin.cases order (Fin.cases codes (Fin.cases labelSet (Fin.cases rootU (Fin.cases rootIndex (Fin.cases r (Fin.cases chain (Fin.cases root (env))))))))
  let rankMap : Fin (k+8) → Fin (k+80) := Fin.cases (8) (Fin.cases (7) (Fin.cases (6) (Fin.cases (5) (Fin.cases (4) (Fin.cases (3) (Fin.cases (2) (Fin.cases (1) (upother))))))))
  have heRank (i : Fin (k+8)) : other (rankMap i) = rankEnv i := by
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl ((fun _ => rfl))))))))) i
  let upRank : Fin k → Fin (k+8) := fun i : Fin k => i.succ.succ.succ.succ.succ.succ.succ.succ
  change ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => upRank (rho j)) (upRank I) (upRank G) (upRank F) (upRank mul) (upRank q) (upRank bound) (upRank labels) (upRank E) 7 (upRank w) 6 1 0) id (upRank (rho 0)) (upRank I) (upRank (rho 2)) (upRank w)) rankEnv codes order (env (rho 6)) ranks at hRanks
  have hSelected (a d : M.Carrier .set) :
      ForcingCodeSelection.IsSelected other (fun j => upother (rho j)) (upother I) (upother G) (upother F) (upother mul) (upother q) (upother bound) (upother labels) (upother E) 1 (upother w) 2 7 8 a d ↔
      ForcingCodeSelection.IsSelected rankEnv (fun j => upRank (rho j)) (upRank I) (upRank G) (upRank F) (upRank mul) (upRank q) (upRank bound) (upRank labels) (upRank E) 7 (upRank w) 6 1 0 a d :=
    ForcingCodeRanks.selected_reindex rankEnv other rankMap heRank (fun j => upRank (rho j)) (upRank I) (upRank G) (upRank F) (upRank mul) (upRank q) (upRank bound) (upRank labels) (upRank E) 7 (upRank w) 6 1 0 a d
  have hOtherRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => upother (rho j)) (upother I) (upother G) (upother F) (upother mul) (upother q) (upother bound) (upother labels) (upother E) 1 (upother w) 2 7 8) id (upother (rho 0)) (upother I) (upother (rho 2)) (upother w)) other codes order (env (rho 6)) ranks := by
    simpa only [ForcingOrdinalRanks.Ranks,ForcingOrdinalRanks.PredEntry,ForcingCohenSelection.mapRel_lift,ForcingCohenSelection.Lift,ForcingCodeSelection.mapRel_relation hM,id_eq,hSelected,heother,rankEnv,upRank,Fin.cases_succ] using hRanks
  have hSelector : ConstructionGermConditionSelector.Selector (env w) (env (rho 0)) chain germGroup quotient nonidentity (env K) (env (rho 1)) (env B) (env zero) (env high) detector patternOrder (env (rho 2)) selectorDomain selector := hResult.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSigmaName : ForcingNames.IsName (env (rho 6)) sigma := by
    obtain ⟨_,_,_,_,_,_,_,_,hLocal⟩ := hEntrySecond
    exact ForcingHS.isName hLocal.1.1
  have hOrderRel (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (ForcingProductSymmetry.orderFormula (upother (rho 0)) (upother mul)) other x y ↔
      ForcingMapConditions.MapRel (ForcingProductSymmetry.orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,heother]
  constructor
  · intro hLabelsEq
    rw [← hLabelsEq] at hAssignedSecond
    have hOut := ForcingAssignedCompatibility.compatible_one hM hChoice other (fun j => upother (rho j)) (upother I) (upother K) (upother B) (upother w) (upother G) (upother F) (upother mul) (upother one) (upother mu) (upother history) (upother kappa) (upother mark) (upother H) (upother C) (upother incoming) (upother base) (upother q) (upother A) (upother Hq) (upother labelMap) (upother top) (upother bit) (upother labels) (upother E) (upother bound) (upother zero) 1 (upother vertices) 2 (upother names) 7 8 9 3 4 5 12 13 14 6 15 69 60 65 64 (upother diagrams) (upother objImage) (upother objects) (upother maps) 16 17 20 (upother high) 22 25 26 27 70 59 61 68 18 19 21 23 24 (upother Q) (upother pr) 0 62 63 (upother arrows) (upother mapImage) 28 58 71 72 73 30 31 36 37 41 42 43 35 44 32 45 46 49 (upother high) 51 54 33 34 47 48 50 52 53 55 56 66 67 29 57 60 74 75 76 (fun j => upother (families j))
      hK hResult hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hRange hHq hE hChain hCarrier hGroup hRoot hFamily hType hDiagrams hObj hObjects hCommon hRootFiber hSelector hOrder hOtherRanks hTable hCode hSigmaName hVertices hQuotient hProjection hReps hChains hFunctions hGerms hFields he hde hIndex hAssigned hArrows hMaps hMapFamily hVertexFiber hTargetObjects hTarget' hOldCode hOldVertex hExtension hChainSecond hRootSecond hResultSecond hdeSecond hIndexSecond hFieldsSecond hAssignedSecond hRootFiberSecond hVertexFiberSecond hTarget' hOldCodeSecond hOldVertexSecond hExtensionSecond
    change ForcingPrincipalFilter.EqF (orderFormula (upother (rho 0)) (upother mul)) other (env (rho 6)) f commonRoot tau sigma at hOut
    simpa only [ForcingPrincipalFilter.EqF,ForcingEquivariantMix.forces_order_congr hOrderRel,heother] using hOut
  · intro hEntryFirst hEq
    have hEqOther : ForcingPrincipalFilter.EqF (orderFormula (upother (rho 0)) (upother mul)) other (env (rho 6)) f commonRoot tau sigma := by
      simpa only [ForcingPrincipalFilter.EqF,ForcingEquivariantMix.forces_order_congr hOrderRel] using hEq
    have hOut := ForcingAssignedCompatibility.compatible_inj hM hChoice other (fun j => upother (rho j)) (upother I) (upother K) (upother B) (upother w) (upother G) (upother F) (upother mul) (upother one) (upother mu) (upother history) (upother kappa) (upother mark) (upother H) (upother C) (upother incoming) (upother base) (upother q) (upother A) (upother Hq) (upother labelMap) (upother top) (upother bit) (upother labels) (upother E) (upother bound) (upother zero) 1 (upother vertices) 2 (upother names) 7 8 9 3 4 5 12 13 14 6 15 69 60 65 64 (upother diagrams) (upother objImage) (upother objects) (upother maps) 16 17 20 (upother high) 22 25 26 27 70 59 61 77 68 18 19 21 23 24 (upother Q) (upother pr) 0 62 63 (upother arrows) (upother mapImage) 28 58 71 72 73 30 31 36 37 41 42 43 35 44 32 45 46 49 (upother high) 51 54 33 34 47 48 50 52 53 55 56 66 67 29 57 78 74 75 76 79 (fun j => upother (families j))
      hK hResult hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hRange hHq hE hChain hCarrier hGroup hRoot hFamily hType hDiagrams hObj hObjects hCommon hRootFiber hSelector hOrder hOtherRanks hTable hCode hSigmaName hVertices hQuotient hProjection hReps hChains hFunctions hGerms hFields he hde hIndex hAssigned hArrows hMaps hMapFamily hVertexFiber hTargetObjects hTarget' hOldCode hOldVertex hExtension hChainSecond hRootSecond hResultSecond hdeSecond hIndexSecond hFieldsSecond hAssignedSecond hRootFiberSecond hVertexFiberSecond hTargetSecond hOldCodeSecond hOldVertexSecond hExtensionSecond hq hChain hChainSecond hDataSecond.1 hCodeSecond hEntryFirst hEntrySecond hEqOther
    exact hOut

end PPAC.Migration.ForcingAssignedRecordCompatibility
