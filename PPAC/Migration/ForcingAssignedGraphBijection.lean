/- Fixed AssignedGraphs.assignmentGraph:100-105 and assignmentGraph_bijection:253-269.
Construct the actual HS/supported graph name for the decoded Assigned relation
from ForcingRelationGraphSupport.construct and ForcingAssignedGraphMove.holds_move,
then combine ForcingAssignedRelation.{monotone,congruent,regular},
ForcingRelationGraphFunctions.{graph_surjection,graph_injection}, and
ForcingAssignedGraph{Total,One,Onto,Inj} in the SAME internal L. -/
import PPAC.Migration.ForcingAssignedRelation
import PPAC.Migration.ForcingAssignedGraphMove
import PPAC.Migration.ForcingAssignedGraphOne
import PPAC.Migration.ForcingAssignedGraphInj
import PPAC.Migration.ForcingAssignedGraphTotal
import PPAC.Migration.ForcingAssignedGraphOnto
import PPAC.Migration.ForcingRelationGraphFunctions

namespace PPAC.Migration.ForcingAssignedGraphBijection
ppac_model M in_universe u
open Source.SetLanguage (args3)
open ForcingSupportSize (MapsTo Injection)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (actionFormula)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain)
open ForcingRelationGraphApplication (actionAt hs_actionAt)
open ForcingAssignedGraphTotal (AllCounts allCounts allCounts_freeClosed allCounts_semantics)
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

private theorem witness_reindex (hM : FirstOrder.Theory.Models M nativeZF) {k m : Nat}
    (env : Fin k → M.Carrier .set) (other : Fin m → M.Carrier .set) (up : Fin k → Fin m)
    (he : ∀ i, other (up i) = env i) (rho : Fin 7 → Fin k)
    (I G F mul q bound labels E w top K B zero Q labelMap bit : Fin k) (families : Fin 16 → Fin k)
    (p x y : M.Carrier .set) :
    ForcingAssignedGraph.Witness hM other (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up w) (up top) (up K) (up B) (up zero) (up Q) (up labelMap) (up bit) (fun j => up (families j)) p x y ↔
      ForcingAssignedGraph.Witness hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x y := by
  have hOrder (a b : M.Carrier .set) :
      MapRel (orderFormula (up (rho 0)) (up mul)) other a b ↔ MapRel (orderFormula (rho 0) mul) env a b := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  simp only [ForcingAssignedGraph.Witness,he,hOrder,
    ForcingAssigned.assigned_reindex hM env other up he,
    ForcingEquivariantMix.forces_order_congr hOrder]

private theorem holds_reindex (hM : FirstOrder.Theory.Models M nativeZF) {k m : Nat}
    (env : Fin k → M.Carrier .set) (other : Fin m → M.Carrier .set) (up : Fin k → Fin m)
    (he : ∀ i, other (up i) = env i) (rho : Fin 7 → Fin k)
    (I G F mul q bound labels E w top K B zero Q labelMap bit : Fin k) (families : Fin 16 → Fin k)
    (p x y : M.Carrier .set) :
    ForcingAssignedGraph.Holds hM other (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up w) (up top) (up K) (up B) (up zero) (up Q) (up labelMap) (up bit) (fun j => up (families j)) p x y ↔
      ForcingAssignedGraph.Holds hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x y := by
  have hOrder (a b : M.Carrier .set) :
      MapRel (orderFormula (up (rho 0)) (up mul)) other a b ↔ MapRel (orderFormula (rho 0) mul) env a b := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  simp only [ForcingAssignedGraph.Holds,he,hOrder,witness_reindex hM env other up he]

/-- Pinned AssignedGraphs.graphRelation_move:90-98 as ForcingRelationGraphSupport.Moves
on the actual decoded Source relation. -/
theorem relation_moves (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul mu q A Hq labelMap top bit labels E bound zero Q : Fin k) (families : Fin 16 → Fin k)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq)) :
    ForcingRelationGraphSupport.Moves
      (ForcingAssignedRelation.relation rho I G F mul q bound labels E w top K B zero Q labelMap bit families)
      env rho G F Hq := by
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hSmall : ForcingSupportSize.Small (env w) (env mu) := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨hLabelsHS,hLabelsFixed⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hSmall hLabelMap hTop hLabels
  have hBound := ForcingLocalNameTransport.bound_supported hM hp hG hLabelsHS hLabelsFixed ((ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound)
  intro pi hpiHq a ha p p' x y x' y' _ hpp _ _ hxx hyy hRel
  obtain ⟨hpiG,hFixes⟩ := (hHq pi).mp hpiHq
  have hpi := (hG pi).mp hpiG
  have hFixComp := ForcingComponentMove.root_fixed hpi hq hRange hFixes
  obtain ⟨inv,hi,hpii⟩ := ForcingConditionGraphs.exists_inverse hM hpi
  obtain ⟨c,hc,hcg⟩ := ForcingConjugationGraph.exists_graph hM hG hpi hi hpii
  have hr := (ForcingProductFamily.mapRel_action (fun j => env (rho j)) pi a).mp ha
  obtain ⟨ai,hiA⟩ := ForcingProductFamily.exists_action hM hp hi
  let other : Fin (k+5) → M.Carrier .set := Fin.cases ai (Fin.cases a (Fin.cases c (Fin.cases inv (Fin.cases pi env))))
  let up : Fin k → Fin (k+5) := fun i => i.succ.succ.succ.succ.succ
  have he (i : Fin k) : other (up i) = env i := rfl
  have hData : ForcingProductCovariance.SystemData (fun j => other (up (rho j))) (other (up I)) (other (up K)) (other (up B)) (other (up w)) (other (up G)) (other (up F)) (other (up mu)) (other 4) (other 3) (other 2) (other 1) (other 0) :=
    ⟨hp,hG,hpi,hi,hpii,hc,hcg,hr,hiA,hF⟩
  have hHolds := (ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x y).mp hRel
  have hOther := (holds_reindex hM env other up he rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x y).mpr hHolds
  have hMoved := ForcingAssignedGraphMove.holds_move hM other (fun j => up (rho j))
    (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up w) (up top)
    (up K) (up B) (up zero) (up Q) (up labelMap) (up bit) (up mu) 4 3 2 1 0
    (fun j => up (families j)) hData hq hFixComp hBound hLabelMap hTop hpp hxx hyy hOther
  exact (ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p' x' y').mpr
    ((holds_reindex hM env other up he rho I G F mul q bound labels E w top K B zero Q labelMap bit families p' x' y').mp hMoved)

/-- Pinned AssignedGraphs.assignmentGraph:100-105. Construct the actual HS
and Fix(q.range)-supported graph name for the Assigned relation. -/
theorem exists_assignmentGraph (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul mu q A Hq labelMap top bit labels E bound zero Q name : Fin k) (families : Fin 16 → Fin k)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hEHS : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hName : ForcingQuotientName.Quotient env rho G F mul I K labelMap top bit labels E (env name)) :
    ∃ graph, ForcingRelationGraph.Graph (orderFormula (rho 0) mul)
        (ForcingAssignedRelation.relation rho I G F mul q bound labels E w top K B zero Q labelMap bit families)
        env (rho 6) top labels name graph ∧
      ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) graph ∧
      ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) graph := by
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hSmall : ForcingSupportSize.Small (env w) (env mu) := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨A',hA',hAI,hASmall⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hq hSmallD
  have hAA := ForcingCohenOrderAction.image_unique hM hRange hA'
  have hAI' : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x (env A) →
      (Project.FirstOrderSemantics.reduct M).mem x (env I) := hAA ▸ hAI
  have hASmall' : ForcingSupportSize.Small (env A) (env mu) := hAA ▸ hASmall
  have hGroup := ForcingConjugationGraph.fixing_subgroup hM hG hHq hAI'
  have hHF : (Project.FirstOrderSemantics.reduct M).mem (env Hq) (env F) :=
    (hF (env Hq)).mpr ⟨hGroup,env A,env Hq,hAI',hASmall',hHq,fun _ h => h⟩
  obtain ⟨hLabelsHS,hLabelsFixed⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hSmall hLabelMap hTop hLabels
  obtain ⟨hNameHS,hNameFixed⟩ := ForcingQuotientName.hs_and_fixed hM env rho G F mul I K labelMap top bit labels E hp hG hF hw hMu hLabelMap hTop hLabels hEHS hName
  have hfixX : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env labels) :=
    fun g hg a ha => hLabelsFixed g (hGroup.1 g hg) a ha
  have hfixY : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env name) :=
    fun g hg a ha => hNameFixed g (hGroup.1 g hg) a ha (hE g hg a ha)
  have hMoves := relation_moves hM env rho I K B w G F mul mu q A Hq labelMap top bit labels E bound zero Q families
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound hq hRange hHq
  exact ForcingRelationGraphSupport.construct hM
    (ForcingAssignedRelation.relation rho I G F mul q bound labels E w top K B zero Q labelMap bit families)
    env rho I K B w G F Hq mul top labels name
    hp hG hNormal hGroup hTop hLabelsHS hNameHS hfixX hfixY hMoves hHF

/-- Pinned AssignedGraphs.assignmentGraph_bijection:253-269. -/
theorem assignmentGraph_bijection (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 name z0 Qcuts Rcuts realTop groundValues lo : Fin k)
    (families : Fin 16 → Fin k) {graph : M.Carrier .set}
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
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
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
    (hQ : ConstructionFractionOrder.Carrier (env w) (env Qcuts))
    (hR : ConstructionRealCuts.CutCarrier hM (env w) (env Qcuts) (env Rcuts))
    (hTopCut : ConstructionRealCuts.Cut hM (env w) (env Qcuts) (env realTop))
    (hObjFields : ConstructionRoundFields.ObjectFields hM (env w) (env Qcuts) (env Rcuts) (env realTop) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C))
    (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hd0 : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d0))
    (hz0 : ForcingSupportingRoot.Code (env z0) (env d0) (env q))
    (hEHS : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hName : ForcingQuotientName.Quotient env rho G F mul I K labelMap top bit labels E (env name))
    (hUncountable : ¬ ForcingSupportSize.Small (env K) (env w))
    (hCoding : Injection (env K) (env groundValues) (env labelMap))
    (hLo : (Project.FirstOrderSemantics.reduct M).mem (env lo) (env B))
    (hBit : (Project.FirstOrderSemantics.reduct M).mem (env bit) (env B))
    (hBits : env lo ≠ env bit)
    (hGraph : ForcingRelationGraph.Graph (orderFormula (rho 0) mul)
      (ForcingAssignedRelation.relation rho I G F mul q bound labels E w top K B zero Q labelMap bit families)
      env (rho 6) top labels name graph) :
    ForcingFormula.Force (orderFormula (rho 0) mul) (domain rho G F) env
      (args3 graph (env labels) (env name)) (env (rho 6)) (env z0)
      ((Source.SetLanguage.surjection 0 1 2).conj (Source.SetLanguage.injection 0 1 2)) := by
  let rel := ForcingAssignedRelation.relation rho I G F mul q bound labels E w top K B zero Q labelMap bit families
  let v := args3 graph (env labels) (env name)
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hz0W := ForcingSupportingRoot.code_mem hp hd0 hq hz0
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hSmall : ForcingSupportSize.Small (env w) (env mu) := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨hLabelsHS,_⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hSmall hLabelMap hTop hLabels
  obtain ⟨hNameHS,_⟩ := ForcingQuotientName.hs_and_fixed hM env rho G F mul I K labelMap top bit labels E hp hG hF hw hMu hLabelMap hTop hLabels hEHS hName
  have hmono := ForcingAssignedRelation.monotone hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit one families hm hp
  have hcongr := ForcingAssignedRelation.congruent hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit one families hm hp
  have hregular := ForcingAssignedRelation.regular hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit one families hm hp
  have htotal : ForcingRelationGraphFunctions.Total (orderFormula (rho 0) mul) (actionAt rho) rel env (env (rho 6)) (env G) (env F) (env labels) (env name) (env z0) := by
    intro x _ p _ hp0 hMX r hr hrp
    obtain ⟨s,hs,hsr,y,hyHS,hMY,hHolds⟩ := ForcingAssignedGraphTotal.holds_total hM hChoice env rho
      I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 name z0 families
      hK hm hJ hp hG hF hw hMu hI hSmallD hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains hArrows hMaps hMapFamily hRecords hProjections hCounts hMark hCard hd0 hz0 hEHS hName hp0 hMX r hr hrp
    exact ⟨s,hs,hsr,y,(hs_actionAt env rho (env G) (env (rho 6)) (env F) y).mpr hyHS,hMY,
      (ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families s x y).mpr hHolds⟩
  have hone : ForcingRelationGraphFunctions.One (orderFormula (rho 0) mul) (actionAt rho) rel env (env (rho 6)) (env G) (env F) (env z0) := by
    intro p _ _ x y z _ _ _ hxy hxz
    exact ForcingAssignedGraphOne.holds_one hM hChoice env rho
      I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records groundValues lo families
      hK hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains hArrows hMaps hMapFamily hRecords hProjections hUncountable hCoding hLo hBit hBits
      ((ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x y).mp hxy)
      ((ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x z).mp hxz)
  have honto : ForcingRelationGraphFunctions.Onto (orderFormula (rho 0) mul) (actionAt rho) rel env (env (rho 6)) (env G) (env F) (env labels) (env name) (env z0) := by
    intro y _ p _ hp0 hMY r hr hrp
    obtain ⟨s,hs,hsr,x,hxHS,hMX,hHolds⟩ := ForcingAssignedGraphOnto.holds_onto hM hChoice env rho
      I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records d0 name z0 Qcuts Rcuts realTop families
      hK hm hJ hp hG hF hw hMu hI hSmallD hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hNames hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains hArrows hMaps hMapFamily hRecords hProjections hCounts hQ hR hTopCut hObjFields hMark hCard hd0 hz0 hEHS hName hp0 hMY r hr hrp
    exact ⟨s,hs,hsr,x,(hs_actionAt env rho (env G) (env (rho 6)) (env F) x).mpr hxHS,hMX,
      (ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families s x y).mpr hHolds⟩
  have hinj : ForcingRelationGraphFunctions.Injective (orderFormula (rho 0) mul) (actionAt rho) rel env (env (rho 6)) (env G) (env F) (env z0) := by
    intro p _ _ x y z _ _ _ hxz hyz
    exact ForcingAssignedGraphInj.holds_inj hM hChoice env rho
      I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records families
      hK hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains hArrows hMaps hMapFamily hRecords hProjections
      ((ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x z).mp hxz)
      ((ForcingAssignedRelation.relation_semantics hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p y z).mp hyz)
  rw [ForcingFormula.force_conj]
  exact ⟨ForcingRelationGraphFunctions.graph_surjection hM env rho G F mul top labels name rel v 0 1 2
      hp hG hNormal hTop hpre hLabelsHS hNameHS hmono hcongr hregular hGraph rfl rfl htotal hone honto hz0W,
    ForcingRelationGraphFunctions.graph_injection hM env rho G F mul top labels name rel v 0 1 2
      hp hG hNormal hTop hpre hLabelsHS hNameHS hmono hcongr hregular hGraph rfl rfl htotal hone hinj hz0W⟩

end PPAC.Migration.ForcingAssignedGraphBijection
