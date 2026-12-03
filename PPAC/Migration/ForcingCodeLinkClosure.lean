/- Pinned CodeLinks.links_descend:405 and working_linked:421.
Reuse root reflection and exact glued representatives; keep literal names/codes. -/
import PPAC.Migration.ForcingLinkedWorking

namespace PPAC.Migration.ForcingCodeLinkClosure
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCofinal (Chain EncodedArrow EncodedCommon)
open ForcingTailCodes (ChainCode At Entry Represents)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

model_theorem working_linked_at ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names : Fin k) (vertex d a : M.Carrier .set)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hd : (Project.FirstOrderSemantics.reduct M).mem d (env (rho 3)))
    (_ha : ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) a)
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d a)
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) vertex) :
    ∃ tau, Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertex tau ∧
      ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) d vertex tau a := by
  obtain ⟨g,oi,objects,S,mi,maps,P,Q,gluePr,b,hg,hBundle,hb,hRep⟩ := hWorks d hd (fun _ h => h)
  obtain ⟨hObjMap,hObj,hS,hMap,hMaps,hP,hGlue,hQ,hProjection⟩ := hBundle
  have hgf := ForcingPrincipalFilter.principal_filter hd hg
  have hSys := ForcingEligibleSystem.system_of_families hM hChoice env rho G F mul
    hw hMu hI hSmall hMergers hRow hm hp hG hF hLabelMap hTop hLabels hLabelBound hgf hq hAq hHq hE hObj hS hMaps
  have hCoh := ForcingComponentFibers.coherent_of_system hM hm hJ hp.2.2.2.1 hObjMap hS hMap hSys (q := env q)
  obtain ⟨hAll,hComm⟩ := ForcingComponentGluing.gluing_laws hM hm hJ hp.2.2.2.1 hObjMap hS hMap hSys hP hGlue hQ hProjection
  obtain ⟨tau,hAt⟩ := ForcingTailCodes.at_total hM hp.2.2.2.1 hObjMap hObj hAll hCommon hb
  exact ⟨tau,ForcingTailCodes.at_entry hAt,
    ForcingCodeLinkRepresentation.links_of_represents_at hM (ForcingPairUnion.domain rho G F) env rho mul hm hp
      hp.2.2.2.1 hObjMap hObj hMaps hCoh hAll hComm hw hChain hd hg hVertices hRep hAt⟩

model_theorem working_linked_over ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex : Fin k) (d a : M.Carrier .set)
    ⟪assignedDiagramAndLabels⟫
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hd : (Project.FirstOrderSemantics.reduct M).mem d (env (rho 3)))
    (_ha : ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) a)
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d a)
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env vertex)) :
    ∃ tau, Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) d (env vertex) tau a := by
  exact working_linked_at hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names (env vertex) d a hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hd _ha hWorks hCommon

end PPAC.Migration.ForcingCodeLinkClosure
