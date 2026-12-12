/- Fixed OrbitAssignments.corrected_stable:30-40. Consume the already proved
Preliminary stability and StableAt permutation on the actual inverse representative.
No new forcing, locality or choice backend. -/
import PPAC.Migration.ForcingGermCorrected
import PPAC.Migration.ForcingGermLocality
import PPAC.Migration.ForcingStableAt

namespace PPAC.Migration.ForcingGermCorrectedStable
ppac_model M in_universe u
open ForcingGermCorrected (Corrected corrected)
open ForcingStableAt (StableAt stableAt)
open ForcingProductSymmetry (orderFormula)
open ConstructionComponentCofinal (Chain)
open ForcingTailCodes (Entry)
open ForcingSupportSize (Injection)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

model_theorem stable_reindex ⟪assignmentReindexing⟫
    (G F mul bound labels E : Fin k) (d vertex tau : M.Carrier .set) :
    StableAt (orderFormula (base (rho 0)) (base mul)) (ForcingPairUnion.domain (fun j => base (rho j)) (base G) (base F))
      other (fun j => other (base (rho j))) (other (base G)) (other (base F)) (other (base mul))
      (other (base bound)) (other (base labels)) (other (base E)) d vertex tau ↔
    StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
      env (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) d vertex tau := by
  have hR (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (orderFormula (base (rho 0)) (base mul)) other x y ↔
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  have hH (x : M.Carrier .set) :
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain (fun j => base (rho j)) (base G) (base F)) other x ↔
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env x := by
    simp only [ForcingPairUnion.domain_semantics,he]
  simp only [StableAt,he,ForcingSeparation.force_congr hR hH,
    ForcingForcedAvailability.Carrier,ForcingForcedAvailability.Available,ForcingPrincipalFilter.EqF,
    ForcingEquivariantMix.forces_order_congr hR]

/-- Labels and their name bound are supported by the full group. -/
theorem label_support (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 7 → M.Carrier .set)
    {I K B w mu G F labelMap top bit labels bound : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingSupportFilter.Filter I G mu F)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hc : ForcingConditionGraphs.FunctionOn K labelMap) (ht : ForcingWithTopCarrier.Empty top)
    (hl : ForcingLabelSet.LabelSet (v 6) I K labelMap top bit labels)
    (hb : ForcingLabelBound.LabelBound (v 6) I K labelMap top bit bound) :
    ForcingNormalFilter.Normal I G F ∧ ForcingSupportedNames.Supported v G labels ∧
      ForcingSupportedNames.Supported v G bound := by
  have normal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have small := (ForcingSupportSize.native_small hM w mu).mpr hMu.2
  obtain ⟨hs,fixed⟩ := ForcingLabelSet.HS_and_fixed hM v hp hG normal hF hw small hc ht hl
  exact ⟨normal,fixed,ForcingLocalNameTransport.bound_supported hM hp hG hs fixed
    ((ForcingLabelBound.bound_iff hM hl).mpr hb)⟩

/-- Transfer stability from the inverse translate of an entry. The premise
exposes the translated entry to the preliminary or corrected assignment. -/
model_theorem stable_of_inverse (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫
    (G F mul bound labels E : Fin k) {I K B w mu one Hq q pi inv act ac d vertex tau oldD oldVertex oldTau : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) one)
    (hNormal : ForcingNormalFilter.Normal I (env G) (env F))
    (hLabels : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env labels))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) Hq (env E))
    (hPiHq : (Project.FirstOrderSemantics.reduct M).mem pi Hq)
    (hPi : ForcingConditionGraphs.Permutation I pi) (hInv : ForcingConditionGraphs.Permutation I inv)
    (hInverse : ForcingConditionGraphs.InverseGraph pi inv)
    (hAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3))
      (env (rho 4)) (env (rho 5)) (env (rho 6)) inv act)
    (hCohen : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) inv ac)
    (hdd : PureKuratowski.PairMember M d oldD ac)
    (hMove : ForcingComponentMove.Move (env (rho 0)) I (env mul) q inv vertex oldVertex)
    (hTau : ForcingStabilizer.Action (env (rho 6)) act tau oldTau)
    (hEntry : Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertex tau)
    (stable : Entry (fun j => env (rho j)) (env G) (env F) (env bound) oldVertex oldTau →
      StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j))
        (env G) (env F) (env mul) (env bound) (env labels) (env E) oldD oldVertex oldTau) :
    StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j))
      (env G) (env F) (env mul) (env bound) (env labels) (env E) d vertex tau := by
  have hReverse : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (hInverse y x).symm
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hInv hPi hReverse
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hPi
  have data : ForcingProductCovariance.SystemData (fun j => env (rho j)) I K B w (env G) (env F) mu inv pi conj act forward :=
    ⟨hp,hG,hInv,hPi,hReverse,hConjPerm,hConj,hAct,hForward,hF⟩
  obtain ⟨entry,backTau⟩ := ForcingStableAt.transport_entry hM data hBound hMove hTau hEntry
  obtain ⟨_,backData⟩ := ForcingLocalNameTransport.reverse_data hM data
  obtain ⟨_,backCohen⟩ := ForcingLocalTransport.part_of_action hForward
  have backD := ForcingAssignmentInvariant.cohen_inverse hp hReverse hCohen backCohen hdd
  have backMove := ForcingComponentMove.move_inverse hInv hReverse hMove
  have rel := (ForcingProductFamily.mapRel_action (fun j => env (rho j)) pi forward).mpr hForward
  let other : Fin (k+1) → M.Carrier .set := Fin.cases forward env
  have keep (i : Fin k) : other i.succ = env i := rfl
  have start := (stable_reindex env other Fin.succ keep rho G F mul bound labels E oldD oldVertex oldTau).mpr (stable entry)
  have result := ForcingStableAt.permute hM other (fun j => (rho j).succ) G.succ F.succ mul.succ 0
    hm backData hNormal hBound (hLabels pi ((hG pi).mpr hPi) forward rel) (hE pi hPiHq forward rel)
    backCohen backD backMove backTau start
  exact (stable_reindex env other Fin.succ keep rho G F mul bound labels E d vertex tau).mp result

model_hypotheses ForcingGermCorrectedStable.supportedGerm :=
  (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
  (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
  (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
  (hEntry : Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) (env tau))
  (hGerm : ConstructionGermCosets.Carrier (env (rho 0)) (env I) (env mul) (env q) (env root) (env germGroup))

model_theorem corrected_stable ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex d tau codes order ranks selection rankBound labelSet tab initialRoot label germGroup quotient nonidentity high detector patternOrder : Fin k)
    ⟪assignedDiagramAndLabels⟫
    ⟪ForcingGermCorrectedStable.supportedGerm⟫
    (h : Corrected hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab initialRoot K B zero germGroup quotient nonidentity high detector patternOrder (env d) (env vertex) (env label) (env tau)) :
    StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau) := by
  obtain ⟨pi,cls,hpi,hClass,hSelected,inv,act,ac,oldD,oldVertex,oldLabel,oldTau,
    hPi,hInv,hInverse,hAct,hCohen,hdd,hMove,hLabel,hTau,hPreliminary⟩ := h
  obtain ⟨hNormal,hLabelsFix,hBound⟩ := ForcingGermCorrectedStable.label_support hM (fun j => env (rho j))
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound
  have fixed := ForcingComponentMove.mem_fixing_of_root hq hAq hHq hG hPi ((hGerm pi).mp hpi).2.1
  apply ForcingGermCorrectedStable.stable_of_inverse hM env rho G F mul bound labels E hp hG hF hm
    hNormal hLabelsFix hBound hE fixed hPi hInv hInverse hAct hCohen hdd hMove hTau hEntry
  intro hOldEntry
  obtain ⟨oldRoot,index,U,oldRange,oldFix,hOldCode,hOldRange,hOldFix,hOldLocal⟩ := hOldEntry
  have entry : Entry (fun j => env (rho j)) (env G) (env F) (env bound) oldVertex oldTau :=
    ⟨oldRoot,index,U,oldRange,oldFix,hOldCode,hOldRange,hOldFix,hOldLocal⟩
  obtain ⟨oldZ,hOldZ⟩ := ForcingSupportingRoot.exists_code hM oldD oldRoot
  have hOldD := (ForcingLocalTransport.part_permutation hCohen).1.2 (env d) oldD hdd
  let other : Fin (k+8) → M.Carrier .set := Fin.cases oldD (Fin.cases oldVertex (Fin.cases oldTau
    (Fin.cases oldLabel (Fin.cases oldRoot (Fin.cases index (Fin.cases U (Fin.cases oldZ env)))))))
  let up : Fin k → Fin (k+8) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ
  have henv (i : Fin k) : other (up i) = env i := rfl
  have hInput := (ForcingAssignmentInvariant.preliminary_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab initialRoot oldD oldVertex oldLabel oldTau).mpr hPreliminary
  have hStable := ForcingGermLocality.preliminary_stable hM hChoice other (fun j => up (rho j))
    (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base)
    (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound)
    (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names)
    1 4 5 6 0 2 7 (up codes) (up order) (up ranks) (up selection) (up rankBound) (up labelSet) (up tab) (up initialRoot) 3
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hChain
    hOldCode hOldD hOldZ hCarrier entry hInput
  have hOldStable : StableAt (orderFormula (up (rho 0)) (up mul)) (ForcingPairUnion.domain (fun j => up (rho j)) (up G) (up F))
      other (fun j => other (up (rho j))) (env G) (env F) (env mul) (env bound) (env labels) (env E) oldD oldVertex oldTau :=
    ⟨oldRoot,index,U,oldRange,oldFix,oldZ,hOldCode,hOldRange,hOldFix,hOldLocal,hOldZ,hStable⟩
  exact (ForcingGermCorrectedStable.stable_reindex env other up henv rho G F mul bound labels E oldD oldVertex oldTau).mp hOldStable


end PPAC.Migration.ForcingGermCorrectedStable
