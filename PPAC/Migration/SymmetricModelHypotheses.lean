import PPAC.Migration.ConstructionModelHypotheses
import PPAC.Migration.ModelHypotheses
import YesMetaZFC.Model.SetTheory.ProjectSemantics

/-! Named hypotheses shared by the symmetric construction. Each block expands
to successive binders of the ordinary theorem. The symbols for models, carriers,
assignments and their parameters refer to the enclosing mathematical context. -/

model_hypotheses assignedDiagramAndLabels :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
  (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
  (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
  (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
  (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
  (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
  (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
  (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
  (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
  (hTop : ForcingWithTopCarrier.Empty (env top))
  (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
  (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
  (hq : Injection (env (rho 0)) (env I) (env q))
  (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
  (hHq : ForcingLabelPermutations.Fixing (env G) (env Aq) (env Hq))

model_hypotheses diagramAssignment :=
  {k : Nat}
  (env : Fin k → M.Carrier .set)
  (rho : Fin 7 → Fin k)

model_hypotheses omegaWithZero :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
  (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)

model_hypotheses modelWithDirectedChoice :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  (hChoice : ConstructionDirectedCardinality.Choice (M := M))

model_hypotheses rankedRootCodes :=
  (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
  (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
  (hRootA : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env rootA))
  (hRootH : ForcingLabelPermutations.Fixing (env G) (env rootA) (env rootH))
  (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env rootH) (env group))
  (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
  (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
  (hSelection : ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env ranks) (env (rho 6)) (env selection))
  (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
  (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))

model_hypotheses orderedModelWithDirectedChoice :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
  (hChoice : ConstructionDirectedCardinality.Choice (M := M))

model_hypotheses boundedLabels :=
  (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
  (hTop : ForcingWithTopCarrier.Empty (env top))
  (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
  (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))

model_hypotheses diagramActionAndFilter :=
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
  (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
  (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))

model_hypotheses activeDiagramSystem :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
  (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
  (hD : Small (env (rho 0)) mu)
  (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
  (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
  (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier I (env G))
  (hFilter : ForcingSupportFilter.Filter I (env G) mu (env F))
  (hp : Injection (env (rho 0)) I p)

model_hypotheses markedOrdinalChoiceDiagram :=
  (hD : Small (env (rho 0)) (env mu))
  (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
  (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
  (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env unit) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env unit))
  (hPres : Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hFilter : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
  (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
  (hProbes : ForcingRootProbes.RootProbes (env index) (env (rho 0)) (env mul) (env unit) (env mark))
  (hIndex : ¬ Small (env index) (env w))

model_hypotheses omegaAndHartogsCardinal :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
  (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
  (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))

model_hypotheses assignmentGraphDiagrams :=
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

model_hypotheses saturationRoundParameters :=
  {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hQ : ConstructionFractionOrder.Carrier w Q)
  (hR : ConstructionRealCuts.CutCarrier hM w Q R)
  (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
  (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
  (hTop : ConstructionRealCuts.Principal hM w Q u top)
  (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
  (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
  (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
  (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
  (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
  (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)

model_hypotheses presentationActionAndFilter :=
  (hPres : Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hF : ForcingNormalFilter.Normal (env I) (env G) (env F))

model_hypotheses diagramFibers :=
  (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
  (hObj : MapsTo (env diagrams) (env objImage) (env objects))
  (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
  (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
  (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
  (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
  (hSys : ForcingEligibleSystem.System (env (rho 0)) (env objects) (env maps))
  (hFibers : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
  (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))

model_hypotheses smallMergerDiagram :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
  (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
  (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
  (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
  (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
  (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))

model_hypotheses supportedChainSelector :=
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

model_hypotheses omegaZeroAndMonoid :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
  (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
  (hm : LeftCancelMonoid D mul e)

model_hypotheses modelFormulaEnvironment :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  {m : Nat}
  (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m)

model_hypotheses directedColimitProjection :=
  (hFam : Family J Domains Muls Units)
  (hE : IndexLaws J E)
  (hT : TransitionLaws J E Domains F)
  (hCons : ConservativeTransitions J E Domains F Muls)
  (hC : Representatives J Domains C)
  (hp : MapsTo C L projection)
  (hL : Carrier J E Domains F C L)
  (hP : Projection J E Domains F C projection)
  (hEq : EqualityLaw J E Domains F projection)
  (hG : MapsTo B L G)

model_hypotheses supportedLabelPresentation :=
  (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
  (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
  (hTop : ForcingWithTopCarrier.Empty (env top))
  (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
  (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
  (hq : Injection (env (rho 0)) (env I) (env q))
  (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
  (hHq : ForcingLabelPermutations.Fixing (env G) (env Aq) (env Hq))
  (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))

model_hypotheses stabilizerSupport :=
  (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
  (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
  (hA : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
  (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
  (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))

model_hypotheses closedCellConstruction :=
  (hv : LeftCancelMonoid V GV e)
  (hc : Conical V GV e)
  (hJ : ConditionalJoins V GV)
  (hStages : Stages V GV e S)
  (hRet : Closure V GV e retained)
  (hT : Timeline hM V I R bottom S)
  (hIndex : Index V I R bottom S index)
  (hCells : ConstructionStepCellSelection.Graph hM w zero one V GV e I R S cells)
  (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV e I R S cells)
  (hGlobal : ConstructionGlobalDependencies.Graph zero V I R bottom S index cells deps)
  (hClosed : ConstructionCountableConservativeHull.DependenciesClosed deps retained)

model_hypotheses conservativeAlphabetTransport :=
  (hmN : LeftCancelMonoid N mulN eN)
  (hAlpha : Alphabet D mul e S I A E)
  (hAlphaN : Alphabet N mulN eN SN IN AN EN)
  (hf : Conservative D N mul mulN f)
  (hPres : PreservesProducts mul mulN f)
  (hAlphabet : AlphabetSimulation S SN A AN E EN f g)
  (hb : PureKuratowski.PairMember M b fb f)
  (hW : WordCarrier w D S mul A b W)
  (hWN : WordCarrier w N SN mulN AN fb WN)
  (hG : MultiplicationGraph hM w D S zero mul A b W E G)
  (hGN : MultiplicationGraph hM w N SN zero mulN AN fb WN EN GN)
  (hUnit : Old zero D e unit)
  (hUnitN : Old zero N eN unitN)

model_hypotheses applicationEnvironment :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  {k : Nat}
  {R : Formula (k+2)}
  {H : Formula (k+1)}
  {env : Fin k → M.Carrier .set}

model_hypotheses modelRelation :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  {n : Nat}
  {R : Formula (n+2)}

model_hypotheses intersectionPlacement :=
  (hs0 : Injection (env (rho 0)) I s0)
  (hs1 : Injection (env (rho 0)) I s1)
  (hv : Injection (env (rho 0)) I v)
  (hs0p : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s0 p)
  (hs1p : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s1 p)
  (hInter : ConstructionDiagramPlacements.RangeIntersection (env (rho 0)) s0 s1 p)
  (hv0 : ForcingDiagramOrder.Le (env (rho 0)) (env mul) v s0)
  (hv1 : ForcingDiagramOrder.Le (env (rho 0)) (env mul) v s1)
  (hRange0 : Range (env (rho 0)) s0 A0)
  (hRange1 : Range (env (rho 0)) s1 A1)
  (hRangeP : Range (env (rho 0)) p Ap)
  (hFix0 : ForcingLabelPermutations.Fixing (env G) A0 fixing0)
  (hFix1 : ForcingLabelPermutations.Fixing (env G) A1 fixing1)
  (hFixP : ForcingLabelPermutations.Fixing (env G) Ap fixingP)

model_hypotheses rootCountingData :=
  (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
  (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
  (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
  (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) d)
  (hRoot : Code (env root) (env r) (env index) (env U))
  (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
  (hmark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
  (hEHS : ForcingHS.HS ForcingProductFamily.actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
  (hCoord : ForcingCohenCoordinates.Cartesian (env (rho 0)) (env K) (env coordS))
  (hLocal : ForcingCohenCoordinates.Cartesian (env coordS) (env B) (env localS))
  (hCodes : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
  (hRange : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env Ar))
  (hFix : ForcingLabelPermutations.Fixing (env G) (env Ar) (env Hr))
  (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env Hr) (env support))
  (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env support) (env codes) (env ranks))
  (hSelection : ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env ranks) (env (rho 6)) (env selection))
  (hz0 : ForcingSupportingRoot.Code z0 d (env r))
  (hTheta : ForcingCheckName.Checked (env top) theta ntheta)

model_hypotheses orbitRepresentatives :=
  (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
  (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env Q))
  (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env pr))
  (hReps : ConstructionGermDetectors.Representatives (env vertices) (env Q) (env (families 0)))
  (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env Q) (env (families 0)) (env (families 1)))

model_hypotheses infiniteOmegaCardinal :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)

model_hypotheses constructibleOrderModel :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))

model_hypotheses stableProbeData :=
  (hrI : Injection (env (rho 0)) (env I) (env r))
  (hpI : Injection (env (rho 0)) (env I) (env p))
  (hsmI : Injection (env (rho 0)) (env I) sm)
  (hAp : ForcingSupportedNames.Range (env (rho 0)) (env p) (env Ap))
  (hHp : ForcingLabelPermutations.Fixing (env G) (env Ap) (env Hp))
  (hXP : ForcingLocalNames.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env Hp) (env XP))
  (ha : (Project.FirstOrderSemantics.reduct M).mem (env a) (env (rho 0)))
  (he : (Project.FirstOrderSemantics.reduct M).mem (env e) (env (rho 0)))
  (hmD : (Project.FirstOrderSemantics.reduct M).mem m (env (rho 0)))
  (hb : (Project.FirstOrderSemantics.reduct M).mem (env b) (env (rho 0)))
  (hae : ForcingDiagramOrder.Product (env mul) (env a) (env e) (env t))
  (hmb : ForcingDiagramOrder.Product (env mul) m (env b) (env t))
  (hSuba : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env r) (env a) (env q))
  (hSubm : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env r) m sm)
  (hSubp : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env r) (env t) (env p))
  (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) (env enum) (env ordinal) (env XP))
  (hList : ForcingCollectedName.Collected ForcingPowerName.trueTest Fin.elim0 (env ordinal) (env enum) (env (rho 6)) (env list))
  (hCopy : ForcingOutsideCopies.Copy (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env G) (env F) (env w) (env bound) (env labels) (env E) (env J) (env delta) (env list) sm record)

model_hypotheses monoidAndPresentation :=
  (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
  (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))

model_hypotheses modelRelationArity :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  {k : Nat}
  {R : Formula (k+2)}

model_hypotheses preorderPresentation :=
  (hpre : ForcingAtomicBasic.PreorderOn R env P)
  (hp : (Project.FirstOrderSemantics.reduct M).mem p P)

model_hypotheses directedLimitData :=
  (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i J)
  (hE : IndexLaws J E)
  (hT : TransitionLaws J E Domains F)
  (hFam : Family J Domains Muls Units)
  (hHom : HomLaws J E Domains F Muls Units)
  (hCons : ConservativeTransitions J E Domains F Muls)
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hQ : ConstructionFractionOrder.Carrier w Q)
  (hR : CutCarrier hM w Q R)
  (hTop : Cut hM w Q top)
  (hWH : WeightFamily J Domains R Heights)
  (hWC : WeightFamily J Domains R Costs)
  (hStableH : Stable J E Domains F Heights)
  (hStableC : Stable J E Domains F Costs)
  (hHB : HeightBounds J Heights top)
  (hCB : CostBounds J Costs top)
  (hUniform : UniformFamily hM w Q J Domains Muls Heights Costs)
  (hSup : SupremumLaws J E Domains F Muls Costs)

model_hypotheses assignmentReindexing :=
  {k n : Nat}
  (env : Fin k → M.Carrier .set)
  (other : Fin n → M.Carrier .set)
  (base : Fin k → Fin n)
  (he : ∀ i, other (base i) = env i)
  (rho : Fin 7 → Fin k)

model_hypotheses sourceConditionMatrices :=
  (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
  (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
  (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))

model_hypotheses diagramSystemMap :=
  (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
  (hObj : MapsTo diagrams objImage objects)
  (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
  (hMaps : MapsTo S mapImage maps)
  (hSys : ForcingEligibleSystem.System D objects maps)

model_hypotheses permutationPresentation :=
  (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
  (hG : ForcingLabelPermutations.Carrier I G)

model_hypotheses mergersAndRows :=
  (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
  (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))

model_hypotheses rationalCutCarrier :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hQ : ConstructionFractionOrder.Carrier w Q)
  (hR : CutCarrier hM w Q R)

model_hypotheses actionAndFilter :=
  (hG : ForcingLabelPermutations.Carrier I (env G))
  (hF : ForcingNormalFilter.Normal I (env G) (env F))

model_hypotheses rankedCohenSelection :=
  (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
  (hRanks : ForcingOrdinalRanks.Ranks (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env order) (env (rho 6)) (env ranks))
  (hSelection : ForcingCollectedName.Collected (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w) env (env codes) (env ranks) (env (rho 6)) (env selection))
  (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))

model_hypotheses quotientWithQuotedFalsum :=
  (d : Data hM w z F H P T X E R)
  (quot : HenkinQuotient.Presentation hM X E R K B)
  (qf : HenkinTrajectory.QuotedFalse (M := M) w F)

model_hypotheses supportedRange :=
  (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
  (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
  (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))

model_hypotheses smallDiagramAndOmega :=
  (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
  (hSmall : ForcingSupportSize.Small (env w) (env mu))

model_hypotheses nativeZFModel :=
  {M : FirstOrder.Structure.{0,0,0,0} ℒ}
  (hM : FirstOrder.Theory.Models M nativeZF)

model_hypotheses twoRationalCuts :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hQ : Carrier w Q)
  (ha : Cut hM w Q a)
  (hb : Cut hM w Q b)

model_hypotheses forcedAvailabilityMaps :=
  (hObjMap : MapsTo (env (rho 4)) oi objects)
  (hObj : ForcingEligibleFamily.Family (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
    (fun j => env (rho j)) (env G) (env F) (env mul) g q bound labels E (env (rho 4)) objects)
  (hS : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env (rho 4)) S)
  (hMap : MapsTo S mi maps)
  (hMaps : ForcingEligibleMapFamily.Family (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
    (fun j => env (rho j)) (env G) (env F) (env mul) g q bound labels E S maps)

model_hypotheses indexedGraphGroup :=
  (hPres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
    (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier I (env G))

model_hypotheses supportedArrowAction :=
  (hp : Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
    (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))
  (hF : ForcingNormalFilter.Normal (env I) (env G) (env F))

model_hypotheses wordCardinalBound :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
  (hD : Small D mu)

model_hypotheses coveringPresentation :=
  (hPres : Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
    (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
  (hG : ForcingLabelPermutations.Carrier (env I) (env G))

model_hypotheses assignedGraphExtension :=
  (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
  (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
  (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
  (hOldCode : ConstructionComponentCarrier.Code vertex oldRoot oldIndex oldIdeal)
  (hOldVertex : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) oldRoot oldIndex oldIdeal)
  (hExtension : ForcingDiagramOrder.Le (env (rho 0)) (env mul) commonRoot oldRoot)
  (hdeSecond : ForcingPowerName.Subset e f)
  (hSecond : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families e vertexSecond otherLabel sigma)
  (hOldCodeSecond : ConstructionComponentCarrier.Code vertexSecond oldRootSecond oldIndexSecond oldIdealSecond)
  (hOldVertexSecond : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) oldRootSecond oldIndexSecond oldIdealSecond)
  (hExtensionSecond : ForcingDiagramOrder.Le (env (rho 0)) (env mul) commonRoot oldRootSecond)
  (hRecords : ForcingOrbitParameterFamily.Family hM env rho I K B w G F mul q bound labels E zero names high objects maps (families 0) (families 1) Q (env records))
  (hProjections : ForcingAssignedParameters.Projections (env high) (env Q) (env records) (env (families 0)) (env (families 1)) (env (families 2)) (env (families 3)) (env (families 4)) (env (families 5)) (env (families 6)) (env (families 7)) (env (families 8)) (env (families 9)) (env (families 10)) (env (families 11)) (env (families 12)) (env (families 13)) (env (families 14)) (env (families 15)))
  (hStrong : ForcingSupportSize.Injection (env (rho 0)) (env I) commonRoot)

model_hypotheses diagramLabelMove :=
  (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
  (hObj : MapsTo diagrams objImage objects) (hObjects : ForcingLabelSystem.Objects D diagrams objects)
  (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)

model_hypotheses selectedRankEnvironment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
  {L : Formula (k+2)} {H : Formula (k+1)} {lp : Fin k → M.Carrier .set}
  {R : Formula (n+2)}

model_hypotheses probeEvaluationStep :=
  (hi : (Project.FirstOrderSemantics.reduct M).mem input W)
  (hn : (Project.FirstOrderSemantics.reduct M).mem n w)
  (hmw : (Project.FirstOrderSemantics.reduct M).mem m w)
  (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf m n)
