/- Fixed OrbitAssignments.orbitAssignment_stable:262. Consume corrected_stable
on the same inverse orbit witnesses and transport StableAt back by the full RootGroup. -/
import PPAC.Migration.ForcingOrbitAssignment
import PPAC.Migration.ForcingGermCorrectedStable
import PPAC.Migration.ForcingStableAt

namespace PPAC.Migration.ForcingOrbitStable
ppac_model M in_universe u
open ForcingOrbitAssignment (OrbitAssignment orbitAssignment)
open ForcingGermCorrectedStable (stable_reindex)
open ForcingStableAt (StableAt stableAt)
open ForcingProductSymmetry (orderFormula)
open ConstructionComponentCofinal (Chain)
open ForcingTailCodes (Entry)
open ForcingSupportSize (Injection)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

model_theorem orbitAssignment_stable ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex d tau codes order ranks selection rankBound labelSet tab initialRoot label germGroup quotient nonidentity high detector patternOrder : Fin k)
    ⟪assignedDiagramAndLabels⟫
    ⟪ForcingGermCorrectedStable.supportedGerm⟫
    (h : OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab initialRoot K B zero germGroup quotient nonidentity high detector patternOrder (env d) (env vertex) (env label) (env tau)) :
    StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env labels) (env E) (env d) (env vertex) (env tau) := by
  obtain ⟨pi,inv,act,ac,oldD,oldVertex,oldTau,oldLabel,hPi,hFix,hInv,hInverse,hAct,hCohen,hdd,hMove,hTau,hk,hLabel,hCorrected⟩ := h
  obtain ⟨hNormal,hLabelsFix,hBound⟩ := ForcingGermCorrectedStable.label_support hM (fun j => env (rho j))
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound
  have fixed := ForcingComponentMove.mem_fixing_of_root hq hAq hHq hG hPi hFix
  apply ForcingGermCorrectedStable.stable_of_inverse hM env rho G F mul bound labels E hp hG hF hm
    hNormal hLabelsFix hBound hE fixed hPi hInv hInverse hAct hCohen hdd hMove hTau hEntry
  intro hOldEntry
  let other : Fin (k+4) → M.Carrier .set := Fin.cases oldD (Fin.cases oldVertex (Fin.cases oldTau (Fin.cases oldLabel env)))
  let up : Fin k → Fin (k+4) := fun i => i.succ.succ.succ.succ
  have henv (i : Fin k) : other (up i) = env i := rfl
  have hInput := (ForcingOrbitAssignment.corrected_reindex hM env other up henv rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab initialRoot K B zero germGroup quotient nonidentity high detector patternOrder oldD oldVertex oldLabel oldTau).mpr hCorrected
  have hOldStable := ForcingGermCorrectedStable.corrected_stable hM hChoice other (fun j => up (rho j)) (up w) (up mu) (up history) (up kappa) (up one) (up mark) (up H) (up C) (up incoming) (up base) (up I) (up K) (up B) (up G) (up F) (up mul) (up labelMap) (up top) (up bit) (up labels) (up bound) (up E) (up q) (up Aq) (up Hq) (up zero) (up root) (up vertices) (up chain) (up names) 1 0 2 (up codes) (up order) (up ranks) (up selection) (up rankBound) (up labelSet) (up tab) (up initialRoot) 3 (up germGroup) (up quotient) (up nonidentity) (up high) (up detector) (up patternOrder)
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hChain hCarrier hOldEntry hGerm hInput
  exact (ForcingGermCorrectedStable.stable_reindex env other up henv rho G F mul bound labels E oldD oldVertex oldTau).mp hOldStable


end PPAC.Migration.ForcingOrbitStable
