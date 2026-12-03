/- Pinned OrbitAssignments.corrected_total/ corrected_onto.
Consume the actual concrete selector and the existing Preliminary density.
All moved conditions, labels, vertices and names are internal set witnesses. -/
import PPAC.Migration.ForcingGermCorrectedStable
import PPAC.Migration.ForcingGermDensity
import PPAC.Migration.ForcingLabelTransport
import PPAC.Migration.ConstructionConcreteSelector

namespace PPAC.Migration.ForcingGermCorrectedDensity
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingComponentFibers (VertexFiber)
open ConstructionComponentCofinal (EncodedCommon Chain)
open ForcingGermDensity (OrdinalCount)
open ForcingGermCorrected (Corrected corrected)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Actual label permutation on the actual fibers; no assumed fiber action. -/
theorem label_move (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q diagrams objImage objects S mapImage maps pi v V X Y x y : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one) (hp : Permutation I pi)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects) (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)
    (hMapFamily : ForcingLabelSystem.Maps objects S maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hMove : ForcingComponentMove.Move D I mul q pi v V)
    (hX : VertexFiber D mul objects maps v X) (hY : VertexFiber D mul objects maps V Y)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x X) (hxy : PureKuratowski.PairMember M x y pi) :
    (Project.FirstOrderSemantics.reduct M).mem y Y := by
  obtain ⟨appImage,apps,hAppMap,hFamily⟩ := ForcingLabelTransport.exists_family hM hp hDiagrams hObj hObjects
  have hApps := ForcingLabelTransport.apps_of_family hp hObj hObjects hAppMap hFamily
  have hNatural := ForcingLabelTransport.natural_of_family hp hObj hObjects hMapFamily hFamily
  have hPres : ForcingReindexSystem.PreservesAvailability D mul pi objects maps objects maps apps :=
    fun _ _ _ _ _ _ _ _ hR hr hT ha hxy hn => ForcingReindexSystem.available_iff hM hm hp
      hDiagrams hObj hObj hS hMaps hMaps hSys hSys hAppMap hApps hNatural hR hr hT ha hxy hn
  obtain ⟨r,a,U,R,hv,hV,_,_,hComp⟩ := hMove
  obtain ⟨r0,a0,U0,Or,hv0,hr,hX⟩ := hX
  obtain ⟨er,ea,eU⟩ := ConstructionComponentCarrier.code_injective hv hv0
  subst r0; subst a0; subst U0
  obtain ⟨R0,a0,U0,OR,hV0,hR,hY⟩ := hY
  obtain ⟨er,ea,eU⟩ := ConstructionComponentCarrier.code_injective hV hV0
  subst R0; subst a0; subst U0
  obtain ⟨f,hf,hfData⟩ := hApps r R Or OR hComp hr hR
  obtain ⟨Of,hOf,_,hRestrict⟩ := ((hFamily r f).mp hf).2
  have eO := ForcingConditionGraphs.function_unique hObj.1 hr hOf
  subst Of
  have hxyf := (hRestrict x y).mpr ⟨hxy,((hX x).mp hx).1⟩
  exact (hY y).mpr ⟨hfData.1.1.2 x y hxyf,
    (ForcingReindexSystem.carrier_iff hPres hComp hr hR hf hxyf).mp ((hX x).mp hx).2⟩

/-- Source hcount: every actual inverse move of this condition, not every condition. -/
def InverseCounts (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup : Fin k) (d : M.Carrier .set) : Prop :=
  ∀ pi inv ac movedD, (Project.FirstOrderSemantics.reduct M).mem pi (env germGroup) →
    Permutation (env I) inv → ForcingConditionGraphs.InverseGraph pi inv →
    ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) inv ac →
    PureKuratowski.PairMember M d movedD ac →
    OrdinalCount hM env rho mul w top selection r labelSet movedD

def inverseCounts {k : Nat} (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) : Project.Formula 1 k :=
  let up : Fin k → Fin (k+4) := fun i => i.succ.succ.succ.succ
  .forallE (.forallE (.forallE (.forallE
    (.imp (.mem (.bound 3) (.bound (up germGroup)))
    (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.permutation (up I) 2))
    (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.inverseGraph 3 2))
    (.imp (ProjectSyntax.encode id (ForcingLocalTransport.cohenPart (up (rho 1)) (up (rho 2)) (up (rho 3)) 2 1))
    (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge 1 (up d) 0))
      (ForcingGermDensity.ordinalCount rho mul w top selection r labelSet up 0)))))))))

theorem inverseCounts_freeClosed {k : Nat} (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) :
    (inverseCounts rho I mul w top selection r labelSet germGroup d).FreeClosed := by
  simp -implicitDefEqProofs [inverseCounts,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
    ForcingGermDensity.ordinalCount_freeClosed]

theorem inverseCounts_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) k) (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) :
    Project.Formula.satisfies env (inverseCounts rho I mul w top selection r labelSet germGroup d) ↔
      InverseCounts hM env.bound rho I mul w top selection r labelSet germGroup (env.bound d) := by
  simp only [inverseCounts,InverseCounts,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingConditionGraphs.permutation_semantics (M := M),ForcingConditionGraphs.inverseGraph_semantics (M := M),
    ForcingLocalTransport.cohenPart_semantics (M := M),KuratowskiZF.source_edge,
    ForcingGermDensity.ordinalCount_semantics hM]
  rfl

theorem corrected_total (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps : Fin k)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G)) (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env Aq) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hRootA : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env rootA))
    (hRootH : ForcingLabelPermutations.Fixing (env G) (env rootA) (env rootH))
    (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env rootH) (env group))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env ranks) (env (rho 6)) (env selection))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env vertex))
    (hj : (Project.FirstOrderSemantics.reduct M).mem (env label) (env labelSet))
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    (hResult : ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) (env germGroup) (env quotient) (env projection) (env reps) (env nonidentity) (env detectorDomain) (env detector) (env detectorSites) (env high) (env B) (env (rho 1)) (env (rho 2)) (env patternCarrier) (env patternOrder) (env selectorDomain) (env selector))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : MapsTo (env diagrams) (env objImage) (env objects))
    (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
    (hArrows : ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) (env diagrams) (env arrows))
    (hMaps : MapsTo (env arrows) (env mapImage) (env maps))
    (hMapFamily : ForcingLabelSystem.Maps (env objects) (env arrows) (env maps))
    (hSys : ForcingEligibleSystem.System (env (rho 0)) (env objects) (env maps))
    (hFibers : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env d)) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      Corrected hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) (env label) tau := by
  obtain ⟨e,he,hde,hGood⟩ := ConstructionConcreteSelector.good_dense hM hResult hd
  obtain ⟨pi,cls,hpi,hClass,hSelected⟩ := ConstructionConcreteSelector.selected_exists hM hResult he hGood
  have hStab := (hResult.1.1 pi).mp hpi
  obtain ⟨inv,hInv,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hStab.1
  have hInvStab := ConstructionGermSeparation.stabilizes_inverse hM hq hStab hInv hInverse
  obtain ⟨act,hAct⟩ := ForcingProductFamily.exists_action hM hp hInv
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hStab.1
  obtain ⟨ac,hCohen⟩ := ForcingLocalTransport.part_of_action hAct
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  have hac := ForcingLocalTransport.part_permutation hCohen
  have hfc := ForcingLocalTransport.part_permutation hForwardCohen
  obtain ⟨oldD,hdd,_⟩ := hac.1.1.2 (env d) ((hp.2.2.1 (env d)).mpr hd)
  obtain ⟨oldE,hee,_⟩ := hac.1.1.2 e ((hp.2.2.1 e).mpr he)
  have hInverseOrder : ForcingCohenOrderAction.OrderPreserving ac := by
    obtain ⟨_,_,_,_,ht,_,_,hGraph⟩ := hCohen
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  have hOldDE := (hInverseOrder e (env d) oldE oldD hee hdd).mpr hde
  have hOldE := (hp.2.2.1 oldE).mp (hac.1.2 e oldE hee)
  have hVertex : ConstructionComponentCarrier.EncodedVertex (env (rho 0)) (env I) (env mul) (env q) (env vertex) := by
    obtain ⟨_,_,_,s,b,V,_,hv,_,hs,_⟩ := hCommon
    exact ⟨s,b,V,hv,hs⟩
  obtain ⟨oldVertex,hMove⟩ := ForcingComponentMove.exists_move hM hInv hInvStab.2.1 hVertex
  obtain ⟨movedRoot,hMoveRoot,hRootCommon⟩ := hInvStab.2.2
  have hMovedCommon := ForcingComponentMove.move_common hM hInv hInvStab.2.1 hMoveRoot hMove hCommon
  have hOldCommon := (ForcingComponentRebase.common_iff hM hm hJ hRootCommon).mpr hMovedCommon
  have hLabelI : (Project.FirstOrderSemantics.reduct M).mem (env label) (env I) := by
    obtain ⟨s,a,U,Os,hCode,hs,hFiber⟩ := hRootFiber
    obtain ⟨n,_,hn⟩ := (((hObjects s Os).mp hs).2 (env label)).mp ((hFiber (env label)).mp hj).1
    exact ((hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)).1.2 n (env label) hn
  obtain ⟨oldLabel,hLabel,_⟩ := hInv.1.1.2 (env label) hLabelI
  obtain ⟨oldFiber,hOldFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj
    (ForcingComponentMove.target_vertex hMoveRoot)
  have hMovedLabel := label_move hM hm hInv hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hMoveRoot hRootFiber hOldFiber hj hLabel
  have hFiberEq := hFibers (env q) (env root) movedRoot (env labelSet) oldFiber hRootCommon hRootFiber hOldFiber
  have hOldLabel : (Project.FirstOrderSemantics.reduct M).mem oldLabel (env labelSet) := hFiberEq.symm ▸ hMovedLabel
  have hCountE : OrdinalCount hM env rho mul w top selection r labelSet oldE := by
    intro f hf hef
    exact hCount pi inv ac oldD hpi hInv hInverse hCohen hdd f hf (fun x hx => hef x (hOldDE x hx))
  obtain ⟨f,tau,hf,hef,hEntry,hPreliminary⟩ := ForcingGermDensity.total_at hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names codes order ranks selection group r rootIndex rootU rootA rootH labelSet (env rankBound) (env tab) oldVertex oldLabel oldE hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hRanks hSelection hFamily hType hRank hTable hOldE hOldCommon hOldLabel hCountE
  obtain ⟨g,hfg,_⟩ := hfc.1.1.2 f ((hp.2.2.1 f).mpr hf)
  have hg := (hp.2.2.1 g).mp (hfc.1.2 f g hfg)
  have hReverse : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (hInverse y x).symm
  have hBackE := ForcingAssignmentInvariant.cohen_inverse hp hReverse hCohen hForwardCohen hee
  have hForwardOrder : ForcingCohenOrderAction.OrderPreserving fc := by
    obtain ⟨_,_,_,_,ht,_,_,hGraph⟩ := hForwardCohen
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  have heg := (hForwardOrder f oldE g e hfg hBackE).mpr hef
  have hBackG := ForcingAssignmentInvariant.cohen_inverse hp hInverse hForwardCohen hCohen hfg
  have hBackMove := ForcingComponentMove.move_inverse hInv hReverse hMove
  obtain ⟨s,a,U,A,Hfix,hCode,hRange,hFixing,hLocal⟩ := hEntry
  obtain ⟨sigma,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hForward).1 tau
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hStab.1 hInv hInverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) pi inv conj forward act :=
    ⟨hp,hG,hStab.1,hInv,hInverse,hConjPerm,hConj,hForward,hAct,hF⟩
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hOmegaSmall := (ForcingSupportSize.native_small hM (env w) (env mu)).mpr hMu.2
  obtain ⟨hLabelsHS,hLabelsFix⟩ := ForcingLabelSet.HS_and_fixed hM (fun j => env (rho j)) hp hG hNormal hF hw hOmegaSmall hLabelMap hTop hLabels
  have hBound := ForcingLocalNameTransport.bound_supported hM hp hG hLabelsHS hLabelsFix ((ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound)
  obtain ⟨s0,a0,U0,R,hCode0,hNewCode,hs,hR,hComp⟩ := hBackMove
  obtain ⟨es,ea,eU⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
  subst s0; subst a0; subst U0
  obtain ⟨newRange,hImage,_⟩ := ForcingLabelConjugacy.exists_image hM hStab.1.1 (J := A)
  obtain ⟨newFix,hNewFix⟩ := ForcingLabelPermutations.exists_fixing hM (env G) newRange
  have hNewRange := ForcingLocalNameTransport.range_image hRange hComp hImage
  have hNewLocal := ForcingLocalNameTransport.local_name_move hM hData hBound (ForcingTailGroup.range_subset hs.1 hRange) hImage hFixing hNewFix hLocal hTau
  have hInverseAction := ForcingProductCovariance.inverse hM hp hStab.1 hInverse hForward hAct
  have hBackTau := ForcingNameConjugacy.inverse_action hM (ForcingProductFamily.action_permutation hForward).1 (ForcingProductFamily.action_permutation hAct).1 hInverseAction (ForcingHS.isName hLocal.1.1) hTau
  obtain ⟨hGerm,_,_,hX,hDet,_,_,_,_,hZero,hHigh,hBits,hCoords,hS,hCover,hWO,_,_⟩ := hResult
  have hSelectedG := ConstructionGermSelected.selected_mono hM hGerm.1 hDet.1 hX hCoords hS hK hCover hWO hZero hHigh hBits he hg heg hSelected
  exact ⟨g,sigma,hg,(fun x hx => heg x (hde x hx)),
    ⟨R,a,U,newRange,newFix,hNewCode,hNewRange,hNewFix,hNewLocal⟩,
    pi,cls,hpi,hClass,hSelectedG,inv,act,ac,f,oldVertex,oldLabel,tau,
    hStab.1,hInv,hInverse,hAct,hCohen,hBackG,hMove,hLabel,hBackTau,hPreliminary⟩


end PPAC.Migration.ForcingGermCorrectedDensity
