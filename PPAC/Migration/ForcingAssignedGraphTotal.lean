/- Fixed AssignedGraphs.graphRelation_total:189. Consume actual whole-orbit
records, existing assigned_total and diagram coverage. The source all-orbit
count hypothesis is an explicit internal formula over the SAME field family. -/
import PPAC.Migration.ForcingAssignedDensity
import PPAC.Migration.ForcingAssignedGraphBounds
import PPAC.Migration.ConstructionDiagramCoverage
import PPAC.Migration.ForcingAssignedParameters
import PPAC.Migration.ForcingAssignedGraph
import PPAC.Migration.ForcingLabelDensity

namespace PPAC.Migration.ForcingAssignedGraphTotal
ppac_model M in_universe u
open ForcingAssigned (Assigned Fields Functions Germs)
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ForcingMapConditions (MapRel)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

def AllCounts (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I mul q w top Q d0 : Fin k)
    (families : Fin 16 → Fin k) : Prop :=
  ∀ d a selection r labelSet,
    ForcingCohenConditions.Condition (env (rho 2)) (env w) d →
    ForcingPowerName.Subset (env d0) d →
    (Project.FirstOrderSemantics.reduct M).mem a (env Q) →
    PureKuratowski.PairMember M a selection (env (families 5)) →
    PureKuratowski.PairMember M a r (env (families 9)) →
    PureKuratowski.PairMember M a labelSet (env (families 7)) →
    ForcingOrbitCounts.RootCounts hM
      (Fin.cases labelSet (Fin.cases r (Fin.cases selection (Fin.cases a (Fin.cases d env)))))
      (fun j => (rho j).succ.succ.succ.succ.succ) I.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ
      q.succ.succ.succ.succ.succ w.succ.succ.succ.succ.succ top.succ.succ.succ.succ.succ 2 1 0 d

def allCounts {k : Nat} (rho : Fin 7 → Fin k) (I mul q w top Q d0 : Fin k)
    (families : Fin 16 → Fin k) : Project.Formula 1 k :=
  let up : Fin k → Fin (k+5) := fun i => i.succ.succ.succ.succ.succ
  .forallE (.forallE (.forallE (.forallE (.forallE
    (.imp (ProjectSyntax.encode id (ForcingCohenConditions.condition (up (rho 2)) (up w) 4))
    (.imp (Project.Formula.subset (.bound (up d0)) (.bound 4))
    (.imp (.mem (.bound 3) (.bound (up Q)))
    (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (up (families 5)) 3 2))
    (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (up (families 9)) 3 1))
    (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (up (families 7)) 3 0))
      (ForcingOrbitCounts.rootCounts (fun j => up (rho j)) (up I) (up mul) (up q) (up w) (up top) 2 1 0 4)))))))))))

theorem allCounts_freeClosed {k : Nat} (rho : Fin 7 → Fin k) (I mul q w top Q d0 : Fin k)
    (families : Fin 16 → Fin k) : (allCounts rho I mul q w top Q d0 families).FreeClosed := by
  simp -implicitDefEqProofs [allCounts,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,Project.Formula.subset,ForcingOrbitCounts.rootCounts_freeClosed]

theorem allCounts_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) k) (rho : Fin 7 → Fin k)
    (I mul q w top Q d0 : Fin k) (families : Fin 16 → Fin k) :
    Project.Formula.satisfies env (allCounts rho I mul q w top Q d0 families) ↔
      AllCounts hM env.bound rho I mul q w top Q d0 families := by
  simp only [allCounts,AllCounts,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_subset_iff,Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),ForcingCohenConditions.condition_semantics (M := M),KuratowskiZF.source_edge,ForcingOrbitCounts.rootCounts_semantics hM]
  rfl

private theorem total_from_records (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 : Fin k) (families : Fin 16 → Fin k)
    (d vertex label vertexLabels : M.Carrier .set)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hCommon : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env Q))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env pr))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env Q) (env (families 0)))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env Q) (env (families 0)) (env (families 1)))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hRecords : ForcingOrbitParameterFamily.Family hM env rho I K B w G F mul q bound labels E zero names high objects maps (families 0) (families 1) Q (env records))
    (hProjections : ForcingAssignedParameters.Projections (env high) (env Q) (env records) (env (families 0)) (env (families 1)) (env (families 2)) (env (families 3)) (env (families 4)) (env (families 5)) (env (families 6)) (env (families 7)) (env (families 8)) (env (families 9)) (env (families 10)) (env (families 11)) (env (families 12)) (env (families 13)) (env (families 14)) (env (families 15)))
    (hCounts : AllCounts hM env rho I mul q w top Q d0 families)
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) d)
    (hdd0 : ForcingPowerName.Subset (env d0) d)
    (hv : (Project.FirstOrderSemantics.reduct M).mem vertex (env vertices))
    (hVertexFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) vertex vertexLabels)
    (hj : (Project.FirstOrderSemantics.reduct M).mem label vertexLabels) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧ ForcingPowerName.Subset d e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertex tau ∧
      Assigned hM env rho I G F mul q bound labels E w top K B zero Q families e vertex label tau := by
  obtain ⟨a,hClass⟩ := ForcingOrbitQuotient.exists_class hM (env (rho 0)) (env I) (env mul) (env q) (env vertices) vertex
  have ha := (hQuotient a).mpr ⟨vertex,hv,hClass⟩
  have hIndex := (hProjection vertex a).mpr ⟨hv,hClass⟩
  obtain ⟨output,hOutput,_⟩ := hRecords.1.2 a ha
  obtain ⟨root,chain,hRootEdge,hChainEdge,hRecord⟩ := hRecords.2 a output hOutput
  obtain ⟨r,rootIndex,rootU,labelSet,codes,order,group,support,fixing,ranks,selection,rankBound,tab,germGroup,quotient,projection,reps,nonidentity,detectorDomain,detector,detectorSites,patternCarrier,patternOrder,selectorDomain,selector,packA,packB,packC,hA,hB,hC,hRecordCode,hRoot,hRootFiber,hData,hResult⟩ := hRecord
  have hFields : Fields env families a root chain codes order ranks selection rankBound labelSet tab r germGroup quotient nonidentity (env high) detector patternOrder :=
    ForcingAssignedParameters.fields_of_record hRecords.1 hOutput hProjections hA hB hC hRecordCode
  let other : Fin (k+32) → M.Carrier .set := Fin.cases a (Fin.cases root (Fin.cases chain (Fin.cases r (Fin.cases rootIndex (Fin.cases rootU (Fin.cases labelSet (Fin.cases codes (Fin.cases order (Fin.cases group (Fin.cases support (Fin.cases fixing (Fin.cases ranks (Fin.cases selection (Fin.cases rankBound (Fin.cases tab (Fin.cases germGroup (Fin.cases quotient (Fin.cases projection (Fin.cases reps (Fin.cases nonidentity (Fin.cases detectorDomain (Fin.cases detector (Fin.cases detectorSites (Fin.cases patternCarrier (Fin.cases patternOrder (Fin.cases selectorDomain (Fin.cases selector (Fin.cases vertexLabels (Fin.cases d (Fin.cases vertex (Fin.cases label (env))))))))))))))))))))))))))))))))
  let upother : Fin k → Fin (k+32) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have heother (i : Fin k) : other (upother i) = env i := rfl
  obtain ⟨hCarrier,hOrder,hGroup,hRootA,hRootH,hIncl,_,_,_,_,hRanks,hSelection,hFamily,hType,hRank,hTable⟩ := hData
  let rankEnv : Fin (k+8) → M.Carrier .set := Fin.cases order (Fin.cases codes (Fin.cases labelSet (Fin.cases rootU (Fin.cases rootIndex (Fin.cases r (Fin.cases chain (Fin.cases root (env))))))))
  let rankMap : Fin (k+8) → Fin (k+32) := Fin.cases (8) (Fin.cases (7) (Fin.cases (6) (Fin.cases (5) (Fin.cases (4) (Fin.cases (3) (Fin.cases (2) (Fin.cases (1) (upother))))))))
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
  change ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => upRank (rho j)) (upRank I) (upRank G) (upRank F) (upRank mul) (upRank q) (upRank bound) (upRank labels) (upRank E) 7 (upRank w) 6 1 0) id (upRank (rho 0)) (upRank I) (upRank (rho 2)) (upRank w)) rankEnv codes ranks (env (rho 6)) selection at hSelection
  have hOtherSelection : ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation (fun j => upother (rho j)) (upother I) (upother G) (upother F) (upother mul) (upother q) (upother bound) (upother labels) (upother E) 1 (upother w) 2 7 8) id (upother (rho 0)) (upother I) (upother (rho 2)) (upother w)) other codes ranks (env (rho 6)) selection := by
    simpa only [ForcingCollectedName.Collected,ForcingCollectedName.Entry,ForcingCollectedName.Admissible,ForcingCohenSelection.mapRel_lift,ForcingCohenSelection.Lift,ForcingCodeSelection.mapRel_relation hM,id_eq,hSelected,heother,rankEnv,upRank,Fin.cases_succ] using hSelection
  have hCount := hCounts d a selection r labelSet hd hdd0 ha hFields.2.2.2.2.2.1 hFields.2.2.2.2.2.2.2.2.2.1 hFields.2.2.2.2.2.2.2.1
  let countEnv : Fin (k+5) → M.Carrier .set := Fin.cases labelSet (Fin.cases r (Fin.cases selection (Fin.cases a (Fin.cases d env))))
  let countMap : Fin (k+5) → Fin (k+32) := Fin.cases 6 (Fin.cases 3 (Fin.cases 13 (Fin.cases 0 (Fin.cases 29 upother))))
  have heCount (i : Fin (k+5)) : other (countMap i) = countEnv i :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) i
  let upCount : Fin k → Fin (k+5) := fun i => i.succ.succ.succ.succ.succ
  have hOtherCount : ForcingOrbitCounts.RootCounts hM other (fun j => upother (rho j)) (upother I) (upother mul) (upother q) (upother w) (upother top) 13 3 6 d :=
    (ForcingOrbitCounts.rootCounts_reindex hM countEnv other countMap heCount (fun j => upCount (rho j)) (upCount I) (upCount mul) (upCount q) (upCount w) (upCount top) 2 1 0 d).mpr hCount
  obtain ⟨e,tau,he,hde,hEntry,hAssigned⟩ := ForcingAssignedDensity.assigned_total hM hChoice other (fun j => upother (rho j)) (upother w) (upother mu) (upother history) (upother kappa) (upother one) (upother mark) (upother H) (upother C) (upother incoming) (upother base) (upother I) (upother K) (upother B) (upother G) (upother F) (upother mul) (upother labelMap) (upother top) (upother bit) (upother labels) (upother bound) (upother E) (upother q) (upother A) (upother Hq) (upother zero) 1 (upother vertices) 2 (upother names) 30 7 8 12 13 9 3 4 5 10 11 14 6 15 31 29 16 17 18 19 20 21 22 23 (upother high) 24 25 26 27 (upother diagrams) (upother objImage) (upother objects) (upother arrows) (upother mapImage) (upother maps) 28 (upother Q) (upother pr) 0 (fun j => upother (families j))
    hw hMu hI hSmallD hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hVertices hCarrier hRoot hRootA hRootH hIncl hOrder hOtherRanks hOtherSelection hFamily hType hRank hTable hd hj hK hResult hDiagrams hObj hObjects hArrows hMaps hMapFamily (ForcingLabelSystem.system_of_families hObj hObjects hMapFamily) hCommon hRootFiber hOtherCount hQuotient hProjection hReps hIndex hChains hFields hVertexFiber
  exact ⟨e,tau,he,hde,hEntry,(ForcingAssigned.assigned_reindex hM env other upother heother rho I G F mul q bound labels E w top K B zero Q families e vertex label tau).mp hAssigned⟩

theorem holds_total (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 name z0 : Fin k) (families : Fin 16 → Fin k)
    {p x : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hCommon : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env Q))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env pr))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env Q) (env (families 0)))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env Q) (env (families 0)) (env (families 1)))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hRecords : ForcingOrbitParameterFamily.Family hM env rho I K B w G F mul q bound labels E zero names high objects maps (families 0) (families 1) Q (env records))
    (hProjections : ForcingAssignedParameters.Projections (env high) (env Q) (env records) (env (families 0)) (env (families 1)) (env (families 2)) (env (families 3)) (env (families 4)) (env (families 5)) (env (families 6)) (env (families 7)) (env (families 8)) (env (families 9)) (env (families 10)) (env (families 11)) (env (families 12)) (env (families 13)) (env (families 14)) (env (families 15)))
    (hCounts : AllCounts hM env rho I mul q w top Q d0 families)
    (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hd0 : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d0))
    (hz0 : ForcingSupportingRoot.Code (env z0) (env d0) (env q))
    (hEHS : ForcingHS.HS ForcingProductFamily.actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hName : ForcingQuotientName.Quotient env rho G F mul I K labelMap top bit labels E (env name))
    (hp0 : MapRel (orderFormula (rho 0) mul) env p (env z0))
    (hx : Forces false (orderFormula (rho 0) mul) env (env (rho 6)) x (env labels) p) :
    ∀ r, (Project.FirstOrderSemantics.reduct M).mem r (env (rho 6)) → MapRel (orderFormula (rho 0) mul) env r p →
      ∃ s, (Project.FirstOrderSemantics.reduct M).mem s (env (rho 6)) ∧ MapRel (orderFormula (rho 0) mul) env s r ∧
        ∃ y, ForcingHS.HS ForcingProductFamily.actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) y ∧
          Forces false (orderFormula (rho 0) mul) env (env (rho 6)) y (env name) s ∧
          ForcingAssignedGraph.Holds hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families s x y := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hpW := ForcingAtomicBasic.condition hM hx
  have hz0W := ForcingSupportingRoot.code_mem hp hd0 hq hz0
  have htW := (hp.2.2.2.2.2 (env top)).mpr (Or.inl hTop)
  have htop (s : M.Carrier .set) (_ : (Project.FirstOrderSemantics.reduct M).mem s (env (rho 6))) : MapRel (orderFormula (rho 0) mul) env s (env top) :=
    (orderFormula_semantics env (rho 0) mul s (env top)).mpr (Or.inl hTop)
  have hSmall : ForcingSupportSize.Small (env w) (env mu) := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  have hLarge : ¬ ForcingSupportSize.Small (env I) (env mu) := by
    intro hsmall
    exact hI.not_cardinalLessOrEqual (SetTheory.ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) ((ForcingSupportSize.native_small hM (env I) (env mu)).mp hsmall)
  intro r hr hrp
  obtain ⟨s,j,n,hs,hsr,hj,hn,hxj⟩ := ((ForcingLabelDensity.mem_labelSet hM (orderFormula (rho 0) mul) env hLabels hpW htW htop).mp hx) r hr hrp
  obtain ⟨d,root,c,hd,hRoot,hc,hcs⟩ := ForcingLabelDensity.exists_condition_below hM hp hm hq hs
  have hcW := ForcingSupportingRoot.code_mem hp hd hRoot hc
  have hcs' := (orderFormula_semantics env (rho 0) mul c s).mpr hcs
  have hcz0 := hpre.2 c s (env z0) hcW hs hz0W hcs' (hpre.2 s r (env z0) hs hr hz0W hsr (hpre.2 r p (env z0) hr hpW hz0W hrp hp0))
  have hBase := (ForcingSupportingRoot.code_le hc hz0).mp ((orderFormula_semantics env (rho 0) mul c (env z0)).mp hcz0)
  obtain ⟨single,hSingle⟩ := ForcingWithTopCarrier.exists_single hM j
  have hJI : (Project.FirstOrderSemantics.reduct M).MemberSubset single (env I) := fun y hy => ((hSingle y).mp hy).symm ▸ hj
  have hJmu := ForcingLabelNames.singleton_small hM hw hSmall hSingle
  obtain ⟨t,ht,hSub,hCover⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard (hm.2.1 (env mark) hMark) hRoot hJI hJmu
  have htr : ForcingDiagramOrder.Le (env (rho 0)) (env mul) t root := ⟨env mark,hMark,hSub⟩
  obtain ⟨index,hIndex,hSubq⟩ := ForcingDiagramPoset.le_trans hm htr hBase.2
  obtain ⟨objectsT,hObjectsT,_⟩ := hObj.1.2 t ((hDiagrams t).mpr ht)
  have hjT := (((hObjects t objectsT).mp hObjectsT).2 j).mpr (hCover j ((hSingle j).mpr rfl))
  obtain ⟨vertex,vertexLabels,hLabelVertex,hVertexFiber,hLabelMem⟩ := ForcingLabelVertices.construct hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hObjectsT hIndex hSubq hjT
  obtain ⟨ideal,hCode,hVertex,_⟩ := hLabelVertex
  have hv := (hVertices vertex).mpr ⟨t,index,ideal,hCode,hVertex⟩
  obtain ⟨e,tau,he,hde,hEntry,hAssigned⟩ := total_from_records hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 families d vertex j vertexLabels
    hK hm hJ hp hG hF hw hMu hI hSmallD hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains hArrows hMaps hMapFamily hRecords hProjections hCounts hd hBase.1 hv hVertexFiber hLabelMem
  obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM e t
  have hzW := ForcingSupportingRoot.code_mem hp he ht hz
  have hzc := (orderFormula_semantics env (rho 0) mul z c).mpr ((ForcingSupportingRoot.code_le hz hc).mpr ⟨hde,htr⟩)
  have hzs := hpre.2 z c s hzW hcW hs hzc hcs'
  have hWitness : ForcingAssignedGraph.Witness hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families z x tau :=
    ⟨e,vertex,j,tau,t,index,ideal,z,n,(hp.2.2.1 e).mpr he,hCode,hVertex,hj,hEntry,hz,hpre.1 z hzW,hAssigned,hn,ForcingAtomicBasic.eq_mono hM hpre hzW hzs hxj,ForcingAtomicBasic.eq_refl hM hpre tau z hzW⟩
  have hBounds := ForcingAssignedGraphBounds.witness_bounds hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q A Hq zero vertices names Q high objects maps records families
    hw hMu hI hSmallD hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hRecords hProjections hChains hEHS hName hWitness
  have hHS : ForcingHS.HS ForcingProductFamily.actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) tau := by
    obtain ⟨_,_,_,_,_,_,_,_,hLocal⟩ := hEntry
    exact hLocal.1.1
  exact ⟨z,hzW,hpre.2 z s r hzW hs hr hzs hsr,tau,hHS,hBounds.2,ForcingAssignedGraph.witness_holds hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit one families hm hp hWitness⟩


end PPAC.Migration.ForcingAssignedGraphTotal
