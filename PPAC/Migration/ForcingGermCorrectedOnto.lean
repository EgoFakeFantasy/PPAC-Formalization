/- Pinned OrbitAssignments.corrected_onto:88-121.
Consume existing StableAt transport, linked-working and Preliminary onto.
The given actual stable name is retained; no independently assigned surrogate. -/
import PPAC.Migration.ForcingGermCorrectedDensity
import PPAC.Migration.ForcingLinkedWorking

namespace PPAC.Migration.ForcingGermCorrectedOnto
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ConstructionComponentCofinal (EncodedCommon Chain)
open ForcingProductSymmetry (orderFormula)
open ForcingGermDensity (OrdinalCount)
open ForcingGermCorrectedDensity (InverseCounts label_move)
open ForcingStableAt (StableAt stableAt)
open ForcingGermCorrected (Corrected corrected)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- The Works subformula of the existing selected_reindex calculation. -/
model_theorem works_reindex ⟪assignmentReindexing⟫ (I G F mul q bound labels E root w chain : Fin k)
    (d a : M.Carrier .set) :
    ForcingPersistentWorks.Works (orderFormula (base (rho 0)) (base mul))
      (ForcingPairUnion.domain (fun j => base (rho j)) (base G) (base F)) other
      (fun j => other (base (rho j))) (other (base I)) (other (base G)) (other (base F))
      (other (base mul)) (other (base q)) (other (base bound)) (other (base labels))
      (other (base E)) (other (base root)) (other (base w)) (other (base chain)) d a ↔
    ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound)
      (env labels) (env E) (env root) (env w) (env chain) d a := by
  have hR (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (orderFormula (base (rho 0)) (base mul)) other x y ↔
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  have hH (x : M.Carrier .set) :
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain (fun j => base (rho j)) (base G) (base F)) other x ↔
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env x := by
    simp only [ForcingPairUnion.domain_semantics,he]
  simp only [ForcingPersistentWorks.Works,ForcingPersistentWorks.Represented,
    ForcingPersistentWorks.Bundle,ForcingTailCodes.Represents,ForcingTailCodes.At,
    ForcingEligibleFamily.Family,ForcingEligibleFamily.Row,
    ForcingEligibleMapFamily.Family,ForcingEligibleMapFamily.MapRow,ForcingEligibleFamily.Data,
    ForcingLocalQuotient.Classes,ForcingLocalQuotient.Projection,ForcingLocalQuotient.Class,
    ForcingEligibleObjects.Carrier,ForcingEligibility.Eligible,ForcingEligibility.EligibleName,
    ForcingLocalAtomic.EqG,
    ForcingSeparation.force_congr hR hH,ForcingEquivariantMix.forces_order_congr hR,he]

model_theorem corrected_onto ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab tau d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps : Fin k)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    ⟪rankedRootCodes⟫
    ⟪assignedDensityTables⟫
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env vertex))
    ⟪ordinalSelectorResult⟫
    ⟪diagramFibers⟫
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env d))
    (hStable : StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau)) :
    ∃ e label, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧ (Project.FirstOrderSemantics.reduct M).mem label (env labelSet) ∧
      Corrected hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) label (env tau) := by
  obtain ⟨e,he,hde,hGood⟩ := ConstructionConcreteSelector.good_dense hM hResult hd
  obtain ⟨pi,cls,hpi,hClass,hSelected⟩ := ConstructionConcreteSelector.selected_exists hM hResult he hGood
  have hStab := (hResult.1.1 pi).mp hpi
  obtain ⟨inv,hInv,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hStab.1
  have hInvStab := ConstructionGermSeparation.stabilizes_inverse hM hq hStab hInv hInverse
  obtain ⟨act,hAct⟩ := ForcingProductFamily.exists_action hM hp hInv
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hStab.1
  obtain ⟨ac,hCohen⟩ := ForcingLocalTransport.part_of_action hAct
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  obtain ⟨oldD,oldE,hdd,hee,hOldDE,hOldE⟩ := ForcingLocalTransport.move_refinement hp.2.2.1 hCohen hd he hde
  have hac := ForcingLocalTransport.part_permutation hCohen
  obtain ⟨oldVertex,movedRoot,hMove,hMoveRoot,hRootCommon,hOldCommon⟩ :=
    ConstructionGermSeparation.move_in_component hM hm hJ hInvStab hCommon
  have hCountE : OrdinalCount hM env rho mul w top selection r labelSet oldE := by
    intro f hf hef
    exact hCount pi inv ac oldD hpi hInv hInverse hCohen hdd f hf (fun x hx => hef x (hOldDE x hx))
  have hReverse : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (hInverse y x).symm
  obtain ⟨oldTau,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hAct).1 (env tau)
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hInv hStab.1 hReverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) inv pi conj act forward :=
    ⟨hp,hG,hInv,hStab.1,hReverse,hConjPerm,hConj,hAct,hForward,hF⟩
  obtain ⟨hNormal,hLabelsFix,hBound⟩ := ForcingGermCorrectedStable.label_support hM (fun j => env (rho j))
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound
  have hInvHq := ForcingComponentMove.mem_fixing_of_root hq hAq hHq hG hInv hInvStab.2.1
  have hRel := (ForcingProductFamily.mapRel_action (fun j => env (rho j)) inv act).mpr hAct
  let movedEnv : Fin (k+1) → M.Carrier .set := Fin.cases act env
  have hEnv (i : Fin k) : movedEnv i.succ = env i := rfl
  have hStableInput := (ForcingGermCorrectedStable.stable_reindex env movedEnv Fin.succ hEnv rho G F mul
    bound labels E (env d) (env vertex) (env tau)).mpr hStable
  have hMoved := ForcingStableAt.permute hM movedEnv (fun j => (rho j).succ) G.succ F.succ mul.succ 0
    hm hData hNormal hBound (hLabelsFix inv ((hG inv).mpr hInv) act hRel) (hE inv hInvHq act hRel)
    hCohen hdd hMove hTau hStableInput
  have hOldStable := (ForcingGermCorrectedStable.stable_reindex env movedEnv Fin.succ hEnv rho G F mul bound labels E oldD oldVertex oldTau).mp hMoved
  obtain ⟨s,index,U,A,Hfix,z,hCode,hRange,hFix,hLocal,hz,hForce,hPermanent⟩ := hOldStable
  let other : Fin (k+7) → M.Carrier .set := Fin.cases oldD (Fin.cases oldVertex (Fin.cases oldTau
    (Fin.cases s (Fin.cases index (Fin.cases U (Fin.cases z env))))))
  let up : Fin k → Fin (k+7) := fun i => i.succ.succ.succ.succ.succ.succ.succ
  have henv (i : Fin k) : other (up i) = env i := rfl
  have hR (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (orderFormula (up (rho 0)) (up mul)) other x y ↔
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,henv]
  have hH (x : M.Carrier .set) :
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain (fun j => up (rho j)) (up G) (up F)) other x ↔
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env x := by
    simp only [ForcingPairUnion.domain_semantics,henv]
  have hForceOther := (ForcingSeparation.force_congr hR hH (ForcingEligibility.isClass 0 1 2) (Source.SetLanguage.args3 oldTau (env labels) (env E)) (env (rho 6)) z).mpr hForce
  have hPermanentOther : ∀ e, (Project.FirstOrderSemantics.reduct M).mem e (env (rho 3)) → ForcingPowerName.Subset oldD e →
      ForcingForcedAvailability.Carrier (orderFormula (up (rho 0)) (up mul)) other (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) e s index oldTau U := by
    simpa only [ForcingForcedAvailability.Carrier,ForcingForcedAvailability.Available,ForcingPrincipalFilter.EqF,
      ForcingEquivariantMix.forces_order_congr hR] using hPermanent
  obtain ⟨a,ha,hWorks,hLinks⟩ := ForcingLinkedWorking.exists_linked_working_of_stable hM hChoice other (fun j => up (rho j))
    (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base)
    (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq)
    (up zero) (up root) (up vertices) (up chain) (up names) 1 3 4 5 0 2 6
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE
    hNames hVertices hChain hCode hOldCommon ⟨s,index,U,A,Hfix,hCode,hRange,hFix,hLocal⟩ (hac.1.2 (env d) oldD hdd) hz hForceOther hPermanentOther
  have hWorksOld := (works_reindex env other up henv rho I G F mul q bound labels E root w chain oldD a).mp hWorks
  change ForcingCodeLinks.Links (orderFormula (up (rho 0)) (up mul)) other (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) oldD oldVertex oldTau a at hLinks
  have hLinksOld : ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) oldD oldVertex oldTau a := by
    simpa only [ForcingCodeLinks.Links,ForcingPrincipalFilter.EqF,ForcingEquivariantMix.forces_order_congr hR] using hLinks
  have hLinksE := ForcingCodeLinks.links_mono hM env rho mul hm hp (hac.1.2 e oldE hee) hOldDE hLinksOld
  have hHS : ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env oldTau :=
    (ForcingPairUnion.domain_semantics env rho G F oldTau).mpr hLocal.1.1
  obtain ⟨f,oldLabel,hf,hef,hPreliminary⟩ := ForcingGermDensity.onto_at hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul top labels bound E q zero root vertices chain names codes order ranks selection group r rootIndex rootU rootA rootH labelSet (env rankBound) (env tab) oldVertex oldE a oldTau
    hw hMu hI hSmall hMergers hRow hm hp hG hF hTop hChain hCarrier hRoot hRootA hRootH hIncl hOrder hRanks hSelection hFamily hType hRank hTable hOldE ((hCarrier a).mpr ha) hHS (ForcingPersistentWorks.works_mono hOldDE hWorksOld) hLinksE hCountE
  obtain ⟨g,hg,heg,hBackG⟩ := ForcingAssignmentInvariant.pull_refinement hp hInverse hCohen hForwardCohen hee hf hef
  have hLabelI : (Project.FirstOrderSemantics.reduct M).mem oldLabel (env I) := by
    obtain ⟨s,a,U,Os,_,hs,hFiber⟩ := hRootFiber
    obtain ⟨n,_,hn⟩ := (((hObjects s Os).mp hs).2 oldLabel).mp ((hFiber oldLabel).mp hPreliminary.1).1
    exact ((hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)).1.2 n oldLabel hn
  obtain ⟨label,hLabel,_⟩ := hStab.1.1.1.2 oldLabel hLabelI
  obtain ⟨forwardRoot,hMoveForward,hCommonForward⟩ := hStab.2.2
  obtain ⟨forwardFiber,hForwardFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj (ForcingComponentMove.target_vertex hMoveForward)
  have hMovedLabel := label_move hM hm hStab.1 hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hMoveForward hRootFiber hForwardFiber hPreliminary.1 hLabel
  have hFiberEq := hFibers (env q) (env root) forwardRoot (env labelSet) forwardFiber hCommonForward hRootFiber hForwardFiber
  have hLabelMem : (Project.FirstOrderSemantics.reduct M).mem label (env labelSet) := hFiberEq.symm ▸ hMovedLabel
  obtain ⟨hGerm,_,_,hX,hDet,_,_,_,_,hZero,hHigh,hBits,hCoords,hS,hCover,hWO,_,_⟩ := hResult
  have hSelectedG := ConstructionGermSelected.selected_mono hM hGerm.1 hDet.1 hX hCoords hS hK hCover hWO hZero hHigh hBits he hg heg hSelected
  exact ⟨g,label,hg,(fun x hx => heg x (hde x hx)),hLabelMem,
    pi,cls,hpi,hClass,hSelectedG,inv,act,ac,f,oldVertex,oldLabel,oldTau,
    hStab.1,hInv,hInverse,hAct,hCohen,hBackG,hMove,(hInverse oldLabel label).mp hLabel,hTau,hPreliminary⟩


end PPAC.Migration.ForcingGermCorrectedOnto
