/- Pinned StableSelectors.preliminaryPoint_invariant:401-408.
Use actual inverse actions and the existing parameter-witness extension method
from ForcingCodeRanks.selected_reindex. The inverse conjugation and Cohen action
are constructed, not assumed. Consumer: Corrected representative independence. -/
import PPAC.Migration.ForcingAssignmentCovariance

namespace PPAC.Migration.ForcingAssignmentInvariant
ppac_model M in_universe u
open ForcingGermPreliminary (Preliminary PreliminaryAt preliminary)
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo)
open ForcingComponentFibers (VertexFiber)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Reuse the same atomic recursion and selected predicate after adding witnesses. -/
model_theorem preliminary_reindex (hM : FirstOrder.Theory.Models M nativeZF) ⟪assignmentReindexing⟫
    (I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r : Fin k)
    (d vertex label tau : M.Carrier .set) :
    Preliminary hM other (fun j => base (rho j)) (base I) (base G) (base F) (base mul)
      (base q) (base bound) (base labels) (base E) (base root) (base w) (base chain)
      (base codes) (base order) (base ranks) (base selection) (base top) (base rankBound)
      (base labelSet) (base tab) (base r) d vertex label tau ↔
    Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r d vertex label tau := by
  have hR (x y : M.Carrier .set) :
      ForcingMapConditions.MapRel (orderFormula (base (rho 0)) (base mul)) other x y ↔
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env x y := by
    simp only [ForcingProductSymmetry.orderFormula_semantics,he]
  simp only [Preliminary,PreliminaryAt,ForcingPairUnion.domain_semantics,
    ForcingCodeRanks.selected_reindex env other base he,ForcingCodeLinks.Links,
    ForcingPrincipalFilter.EqF,ForcingEquivariantMix.forces_order_congr hR,he]

/-- Reverse the same actual Cohen graph using the existing coordinate inverses. -/
theorem cohen_inverse {D I K B w C S X Y P W pi inv ac ai d e : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation D I K B w C S X Y P W)
    (hi : ForcingConditionGraphs.InverseGraph pi inv)
    (hc : ForcingLocalTransport.CohenPart C S X pi ac)
    (hai : ForcingLocalTransport.CohenPart C S X inv ai)
    (hde : PureKuratowski.PairMember M d e ac) : PureKuratowski.PairMember M e d ai := by
  obtain ⟨f,t,hf,hfg,ht,htg,_,ha⟩ := hc
  obtain ⟨fi,ti,hfi,hfig,hti,htig,_,hai⟩ := hai
  have hfiInv := ForcingCohenCoordinates.inverse_graph hf.1 hfi.1 hi hfg hfig
  have htiInv := ForcingCohenCoordinates.inverse_graph ht.1 hti.1 hfiInv htg htig
  obtain ⟨hd,he,hImage⟩ := (ha d e).mp hde
  exact (hai e d).mpr ⟨he,hd,ForcingCohenOrderAction.reverse_image ht htiInv
    ((hp.2.2.1 d).mp hd).1 hImage⟩

/-- Bring a stronger Cohen condition back along the chosen coordinate action.
The returned edge belongs to the same inverse action as the starting edge. -/
theorem pull_refinement {D I K B w C S X Y P W pi inv ac fc d oldD f : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation D I K B w C S X Y P W)
    (inverse : ForcingConditionGraphs.InverseGraph pi inv)
    (back : ForcingLocalTransport.CohenPart C S X inv ac) (forward : ForcingLocalTransport.CohenPart C S X pi fc)
    (old : PureKuratowski.PairMember M d oldD ac) (hf : ForcingCohenConditions.Condition S w f)
    (stronger : ForcingPowerName.Subset oldD f) :
    ∃ e, ForcingCohenConditions.Condition S w e ∧ ForcingPowerName.Subset d e ∧ PureKuratowski.PairMember M e f ac := by
  have perm := ForcingLocalTransport.part_permutation forward
  obtain ⟨e,edge,_⟩ := perm.1.1.2 f ((hp.2.2.1 f).mpr hf)
  have rev : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (inverse y x).symm
  have start := cohen_inverse hp rev back forward old
  have order := ForcingLocalTransport.part_order hp.2.2.1 forward
  exact ⟨e,(hp.2.2.1 e).mp (perm.1.2 f e edge),(order f oldD e d edge start).mpr stronger,
    cohen_inverse hp inverse forward back edge⟩

model_theorem preliminaryPoint_invariant ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group r idx U ranks selection rankBound labelSet tab ac d movedD vertex movedVertex tau movedTau label diagrams objImage objects maps movedLabel : Fin k)
    ⟪ForcingWorksCovariance.covarianceSystem⟫
    ⟪omegaAndHartogsCardinal⟫
    ⟪smallDiagramAndOmega⟫
    ⟪mergersAndRows⟫
    ⟪boundedLabels⟫
    ⟪stabilizerSupport⟫
    ⟪ForcingGermCovariance.germTransport⟫
    ⟪ForcingAssignmentCovariance.diagramFibers⟫
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hLabelMove : PureKuratowski.PairMember M (env label) (env movedLabel) (env pi))
    (hTauName : ForcingNames.IsName (env (rho 6)) (env tau)) :
    Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env movedD) (env movedVertex) (env movedLabel) (env movedTau) ↔
    Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env d) (env vertex) (env label) (env tau) := by
  constructor
  · intro hPreliminary
    obtain ⟨hp,hG,hPi,hInv,hInverse,_,_,hAct,hAI,hF⟩ := hData
    obtain ⟨ci,hci,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hInv hPi
      (fun x y => (hInverse y x).symm)
    have hInverseData : ForcingProductCovariance.SystemData (fun j => env (rho j))
        (env I) (env K) (env B) (env w) (env G) (env F) (env mu)
        (env inv) (env pi) ci (env ai) (env act) :=
      ⟨hp,hG,hInv,hPi,(fun x y => (hInverse y x).symm),hci,hConj,hAI,hAct,hF⟩
    obtain ⟨aci,haci⟩ := ForcingLocalTransport.part_of_action hAI
    have hReverseD := cohen_inverse hp hInverse hc haci hdd
    have hReverseVertex := ForcingComponentMove.move_inverse hPi hInverse hMove
    have hReverseLabel := (hInverse (env label) (env movedLabel)).mp hLabelMove
    have hActionInverse := ForcingProductCovariance.inverse hM hp hPi hInverse hAct hAI
    have hReverseTau := ForcingNameConjugacy.inverse_action hM
      (ForcingProductFamily.action_permutation hAct).1
      (ForcingProductFamily.action_permutation hAI).1 hActionInverse hTauName hTau
    have hInvGroup := (hGroup (env inv)).mpr ⟨(hG (env inv)).mpr hInv,
      ForcingTailGroup.tail_inverse hInverse ((hGroup (env pi)).mp hpiGroup).2⟩
    let other : Fin (k+2) → M.Carrier .set := Fin.cases ci (Fin.cases aci env)
    let up : Fin k → Fin (k+2) := fun j => j.succ.succ
    have henv (j : Fin k) : other (up j) = env j := by
      simp only [other,up,Fin.cases_succ]
    have hInput := (preliminary_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r
      (env movedD) (env movedVertex) (env movedLabel) (env movedTau)).mpr hPreliminary
    have hBack := ForcingAssignmentCovariance.preliminaryPoint_move hM hChoice other (fun j => up (rho j))
      (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up one) (up mu) (up history) (up kappa) (up mark) (up H) (up C) (up incoming) (up base) (up q) (up A) (up Hq) (up labelMap) (up top) (up bit) (up labels) (up E) (up bound) (up inv) (up pi) 0 (up ai) (up act) (up zero) (up root) (up vertices) (up chain) (up names) (up codes) (up order) (up group) (up r) (up idx) (up U) (up ranks) (up selection) (up rankBound) (up labelSet) (up tab) 1 (up movedD) (up d) (up movedVertex) (up vertex) (up movedTau) (up tau) (up movedLabel) (up diagrams) (up objImage) (up objects) (up maps) (up label)
      hm hJ hInverseData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound
      hq hA hHq hE hChain hCarrier hGroup hInvGroup haci hReverseD hRoot hFamily hType hReverseVertex hReverseTau
      hDiagrams hObj hObjects hCommon hRootFiber hReverseLabel hInput
    exact (preliminary_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r
      (env d) (env vertex) (env label) (env tau)).mp hBack
  · intro hPreliminary
    exact ForcingAssignmentCovariance.preliminaryPoint_move hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group r idx U ranks selection rankBound labelSet tab ac d movedD vertex movedVertex tau movedTau label diagrams objImage objects maps movedLabel
      hm hJ hData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound
      hq hA hHq hE hChain hCarrier hGroup hpiGroup hc hdd hRoot hFamily hType hMove hTau
      hDiagrams hObj hObjects hCommon hRootFiber hLabelMove hPreliminary

end PPAC.Migration.ForcingAssignmentInvariant
