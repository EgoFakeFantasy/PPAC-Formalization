/- Pinned CodeLinks.links_stable:313-345. Use the SAME literal linked name
at every stronger internal condition; exact fibers and eligibility are existing. -/
import PPAC.Migration.ForcingForcedAvailability
import PPAC.Migration.ForcingCodeLinkRepresentation

namespace PPAC.Migration.ForcingLinkedStability
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCarrier (Code)
open ConstructionComponentCofinal (Chain EncodedArrow EncodedCommon)
open ForcingTailCodes (ChainCode At Entry Represents)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Same existing stability proof, accepting internally constructed conditions and names. -/
theorem links_stable_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq
      zero root vertices chain names vertex r index U : Fin k) (d tau z a : M.Carrier .set)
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
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hc : Code (env vertex) (env r) (env index) (env U))
    (hd : (Project.FirstOrderSemantics.reduct M).mem d (env (rho 3)))
    (hz : ForcingSupportingRoot.Code z d (env r))
    (ha : ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) a)
    (hEntry : Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau)
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d a)
    (hLinks : ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) d (env vertex) tau a) :
    ForcingFormula.Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (Source.SetLanguage.args3 tau (env labels) (env E)) (env (rho 6)) z (ForcingEligibility.isClass 0 1 2) ∧
    ∀ e, (Project.FirstOrderSemantics.reduct M).mem e (env (rho 3)) → ForcingPowerName.Subset d e →
      ForcingForcedAvailability.Carrier (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F)
        (env mul) (env bound) e (env r) (env index) tau (env U) := by
  have hCommon := ForcingCodeLinks.links_common hM env rho mul hw hChain hLinks
  have hVertex : ConstructionComponentVertices.Vertex (env (rho 0)) (env I) (env mul) (env q) (env r) (env index) (env U) := by
    obtain ⟨_,_,_,r',index',U',_,hc',_,hv,_⟩ := hCommon
    obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hc hc'
    exact hv
  have hall e (he : (Project.FirstOrderSemantics.reduct M).mem e (env (rho 3)))
      (hde : ForcingPowerName.Subset d e) ze (hze : ForcingSupportingRoot.Code ze e (env r)) :
      ForcingFormula.Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
        (Source.SetLanguage.args3 tau (env labels) (env E)) (env (rho 6)) ze (ForcingEligibility.isClass 0 1 2) ∧
      ForcingForcedAvailability.Carrier (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F)
        (env mul) (env bound) e (env r) (env index) tau (env U) := by
    obtain ⟨g,oi,objects,S,mi,maps,P,Q,gluePr,b,hg,hBundle,hb,hRep⟩ := hWorks e he hde
    obtain ⟨hObjMap,hObj,hS,hMap,hMaps,hP,hGlue,hQ,hProjection⟩ := hBundle
    have hgf := ForcingPrincipalFilter.principal_filter he hg
    have hSys := ForcingEligibleSystem.system_of_families hM hChoice env rho G F mul
      hw hMu hI hSmall hMergers hRow hm hp hG hF hLabelMap hTop hLabels hLabelBound hgf hq hAq hHq hE hObj hS hMaps
    have hCoh := ForcingComponentFibers.coherent_of_system hM hm hJ hp.2.2.2.1 hObjMap hS hMap hSys (q := env q)
    obtain ⟨hAll,hComm⟩ := ForcingComponentGluing.gluing_laws hM hm hJ hp.2.2.2.1 hObjMap hS hMap hSys hP hGlue hQ hProjection
    have hAt := ForcingCodeLinkRepresentation.at_of_represents_links hM (ForcingPairUnion.domain rho G F) env rho mul
      hm hp hp.2.2.2.1 hObjMap hObj hMaps hCoh hAll hComm hw hChain he hg ha.1 hEntry hRep
      (ForcingCodeLinks.links_mono hM env rho mul hm hp he hde hLinks)
    obtain ⟨r',index',U',Ar,Hr,Xr,Qr,pr,Or,V,x,p,_,hc',hDr,hr,hV,hx,htx,_,_⟩ := hAt
    obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hc hc'
    have hxO := ((hV x).mp hx).1
    have hActual := ((hV x).mp hx).2
    have hel := (ForcingEligibility.eligible_ofName hM env rho G F mul hm hp hgf hVertex.1 hDr.2.2.2.2.2.1 htx).mp
      ((hDr.2.2.2.2.2.2 x).mp hxO).2.2
    obtain ⟨f,zf,hfg,hzf,hforce⟩ := hel
    have hfg' := (hg f).mp hfg
    have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
    have hzfW := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 f).mp hfg'.1) hVertex.1 hzf
    have hzeW := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 e).mp he) hVertex.1 hze
    have hle := (ForcingProductSymmetry.orderFormula_semantics env (rho 0) mul ze zf).mpr
      ((ForcingSupportingRoot.code_le hze hzf).mpr ⟨hfg'.2,ForcingDiagramPoset.le_refl hm hVertex.1⟩)
    refine ⟨ForcingFormula.mono hM hpre (ForcingEligibility.isClass 0 1 2)
      (Source.SetLanguage.args3 tau (env labels) (env E)) hzfW hzeW hle hforce,?_⟩
    intro n
    rw [hActual n]
    apply and_congr_right
    intro hn
    apply and_congr_right
    intro hni
    exact ForcingForcedAvailability.actual_available_iff hM hChoice env rho G F mul hw hMu hI hSmall hMergers hRow hm hp hG hF
      hLabelMap hTop hLabels hq hAq hHq hE he hg hObjMap hObj hS hMap hMaps hSys hr hDr hVertex.2.1 htx hxO hn hni
  refine ⟨(hall d hd (fun _ h => h) z hz).1,?_⟩
  intro e he hde
  obtain ⟨ze,hze⟩ := ForcingSupportingRoot.exists_code hM e (env r)
  exact (hall e he hde ze hze).2

theorem links_stable_over (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq
      zero root vertices chain names vertex r index U d tau z : Fin k) (a : M.Carrier .set)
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
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hc : Code (env vertex) (env r) (env index) (env U))
    (hd : (Project.FirstOrderSemantics.reduct M).mem (env d) (env (rho 3)))
    (hz : ForcingSupportingRoot.Code (env z) (env d) (env r))
    (ha : ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) a)
    (hEntry : Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) (env tau))
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) (env d) a)
    (hLinks : ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) (env d) (env vertex) (env tau) a) :
    ForcingFormula.Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (Source.SetLanguage.args3 (env tau) (env labels) (env E)) (env (rho 6)) (env z) (ForcingEligibility.isClass 0 1 2) ∧
    ∀ e, (Project.FirstOrderSemantics.reduct M).mem e (env (rho 3)) → ForcingPowerName.Subset (env d) e →
      ForcingForcedAvailability.Carrier (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F)
        (env mul) (env bound) e (env r) (env index) (env tau) (env U) :=
  links_stable_at hM hChoice env rho
    w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq
    zero root vertices chain names vertex r index U (env d) (env tau) (env z) a
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE
    hChain hc hd hz ha hEntry hWorks hLinks

end PPAC.Migration.ForcingLinkedStability
