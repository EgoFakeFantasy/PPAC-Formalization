import PPAC.Migration.ModelHypothesisParameters

/-! Model and construction hypotheses that recur verbatim up to local parameter names. -/

model_hypotheses binaryRelationModelAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
  (R : Formula (n+2)) (params : Fin n → M.Carrier .set)

model_hypotheses twoArityModelAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
  (env : Fin k → M.Carrier .set)

model_hypotheses forcingModelAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
  (env : Fin n → M.Carrier .set)

model_hypotheses omegaAndIndex :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hn : (Project.FirstOrderSemantics.reduct M).mem n w)

model_hypotheses twoOmegaMembers :=
  (hx : (Project.FirstOrderSemantics.reduct M).mem x w)
  (hy : (Project.FirstOrderSemantics.reduct M).mem y w)

model_hypotheses codedGroundPresentation :=
  (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
  (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)

model_hypotheses successorHistoryRow :=
  (hv : Valid hM w Q R top D mul e mark H C B history)
  (hs : (Project.FirstOrderSemantics.reduct M).SuccessorOf B kappa)
  (hf : Matrix B history zero P outerF)
  (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)

model_hypotheses binaryMapModelAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
  {f : Formula (n+2)} {params : Fin n → M.Carrier .set}

model_hypotheses principalUnitCut :=
  (hR : CutCarrier hM w Q R) (hu : Coordinates w u one one)
  (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one) (hUnit : Principal hM w Q u top)

model_hypotheses recursiveTowerRow :=
  (hctx : ConstructionSaturationIterationCases.Context hM w Q values top D mul e mark H C zero one u K mu B)
  (hrec : ConstructionSaturationIteration.Recursive hM w Q values top D mul e mark H C zero one K mu B B history)
  (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
  (hf : ConstructionTowerTransitions.Matrix B history zero P outerF)
  (hr : Row history kappa V mulV unitV markV HV CV terminalLegs baseV kappa)

model_hypotheses sevenPlaceModelAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  {v : Fin 7 → M.Carrier .set}

model_hypotheses ordinalSelectorResult :=
  (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
  (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))

model_hypotheses cutMembershipSpecification :=
  (hCut : ∀ z, (Project.FirstOrderSemantics.reduct M).mem z cut ↔
  (Project.FirstOrderSemantics.reduct M).mem z retained ∧ (Project.FirstOrderSemantics.reduct M).mem z D)

model_hypotheses conservativeComparison :=
  (hO : OldGraph zero D O) (hON : OldGraph zero N ON)
  (hJ : ConditionalJoins D mul) (hA : Conservative D W mul G O) (hC : Conservative N WN mulN GN ON)

model_hypotheses symmetricFunctionAndDomain :=
  (hf : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) f)
  (hX : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) X)

model_hypotheses symmetricNamesForPower :=
  (hs : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) sigma)
  (hnu : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) nu)

model_hypotheses modelOmega :=
  (hM : FirstOrder.Theory.Models M nativeZF) {w : M.Carrier .set}
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)

model_hypotheses forcingLanguageAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
  {R : Formula (k+2)} {H : Formula (k+1)} {params : Fin k → M.Carrier .set}

model_hypotheses cutInOmegaCarrier :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
  (ha : Cut hM w Q a)

model_hypotheses directedTransitionFamily :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  (J E Domains F Muls Units : M.Carrier .set)
  (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i J)
  (hE : IndexLaws J E) (hT : TransitionLaws J E Domains F)
  (hFam : Family J Domains Muls Units)

model_hypotheses omegaAndEmptySet :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hz : ∀ p, ¬ (Project.FirstOrderSemantics.reduct M).mem p zero)

model_hypotheses saturationCardinalBounds :=
  (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
  (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
  (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
  (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
  (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)

model_hypotheses forcingGreatestCondition :=
  (ht : (Project.FirstOrderSemantics.reduct M).mem top P)
  (htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q top)

model_hypotheses assignmentAndSevenParameters :=
  {env : Fin k → M.Carrier .set}
  {v : Fin 7 → M.Carrier .set}

model_hypotheses labelSetInAmbient :=
  (hJI : ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x J →
  (Definitional.Project.FirstOrderSemantics.reduct M).mem x I)

model_hypotheses smallDiagramTowerRow :=
  (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
  (hD : Small D mu)
  (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
  (hRow : ConstructionTowerHistory.Row history kappa D mul e mark H C incoming base kappa)

model_hypotheses nativeZFAndChoiceModel :=
  (hM : FirstOrder.Theory.Models M nativeZF)
  (hZFC : (Project.FirstOrderSemantics.reduct M).Models SetTheory.ZFC)

model_hypotheses forcingAtomicLanguageAssignment :=
  (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
  {L : Formula (k+2)} {H : Formula (k+1)} {lp : Fin k → M.Carrier .set}

model_hypotheses blockTraceIndex :=
  (ht : ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces)
  (hd : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)

model_hypotheses twoBinaryModelRelations :=
  (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
  {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}

model_hypotheses mergerHeightCostBounds :=
  (hHB : ConstructionCutWeights.RangeBound top Height) (hCost : MapsTo D R Cost)
  (hCB : ConstructionProbeGateCap.Bounds top Cost)
