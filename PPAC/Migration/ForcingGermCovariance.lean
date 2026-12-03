/- Pinned GermSelectors.preliminary_permute:143-157.
Move condition, vertex and HS name together; preserve the SAME ground label,
Selected code, rank/type names and table witnesses. No root-fixing premise. -/
import PPAC.Migration.ForcingGermPreliminary
import PPAC.Migration.ForcingCodeLinkCovariance

namespace PPAC.Migration.ForcingGermCovariance
ppac_model M in_universe u
open ForcingGermPreliminary (Preliminary preliminary)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem preliminary_permute (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group r idx U ranks selection rankBound labelSet tab ac d movedD vertex movedVertex tau movedTau label : Fin k)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env pi) (env inv) (env c) (env act) (env ai))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hSmall : ForcingSupportSize.Small (env w) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hA : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hGroup : ForcingTailGroup.TailGroup (env w) (env (rho 0)) (env G) (env chain) (env group))
    (hpiGroup : (Project.FirstOrderSemantics.reduct M).mem (env pi) (env group))
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) (env ac))
    (hdd : PureKuratowski.PairMember M (env d) (env movedD) (env ac))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env idx) (env U))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hMove : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) (env vertex) (env movedVertex))
    (hTau : ForcingStabilizer.Action (env (rho 6)) (env act) (env tau) (env movedTau))
    (hPreliminary : Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env d) (env vertex) (env label) (env tau)) :
    Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env movedD) (env movedVertex) (env label) (env movedTau) := by
  obtain ⟨hj,hTauHS,theta,a,na,ntheta,beta,nbeta,hElig,ha,hRank,hIndex,hTheta,hBeta,hSel,hEqT,hEqR,hLink⟩ := hPreliminary
  have hMovedHS := (ForcingPairUnion.domain_semantics env rho G F (env movedTau)).mpr
    (ForcingProductCovariance.hs_action hM hData (env tau)
      ((ForcingPairUnion.domain_semantics env rho G F (env tau)).mp hTauHS) (env movedTau) hTau)
  have hSelected := (ForcingCodeSelection.isSelected_covariance hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group a
    hm hJ hData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound
    hq hA hHq hE hChain hCarrier ha hGroup hpiGroup hc hdd).mpr hSel
  refine ⟨hj,hMovedHS,theta,a,na,ntheta,beta,nbeta,hElig,ha,hRank,hIndex,hTheta,hBeta,hSelected,?_,?_,?_⟩
  · exact ForcingCodeLinkCovariance.tail_eq_permute_over hM hChoice env rho
      w mu history kappa one mark H C incoming base I K B G F mul pi inv c act ai q A zero root vertices chain group ac d movedD r idx U
      (env selection) ntheta hw hMu hI hSmallD hMergers hRow hm hJ hData hq hA hChain hGroup hpiGroup hc hdd hRoot
      hType.2 (ForcingOrdinalRoot.check_supported hM (fun j => env (rho j)) hData.1 hTop hTheta) hEqT
  · exact ForcingCodeLinkCovariance.tail_eq_permute_over hM hChoice env rho
      w mu history kappa one mark H C incoming base I K B G F mul pi inv c act ai q A zero root vertices chain group ac d movedD r idx U
      na nbeta hw hMu hI hSmallD hMergers hRow hm hJ hData hq hA hChain hGroup hpiGroup hc hdd hRoot
      (hFamily a ha na hRank).2 (ForcingOrdinalRoot.check_supported hM (fun j => env (rho j)) hData.1 hTop hBeta) hEqR
  · exact ForcingCodeLinkCovariance.links_permute_over hM env rho
      I K B w G F mu pi inv c ai one mul act q zero root vertices chain bound names ac d movedD vertex movedVertex tau movedTau a
      hm hData hw hChain ((hCarrier a).mp ha) ((hGroup (env pi)).mp hpiGroup).2 hc hdd hMove hTau hLink

end PPAC.Migration.ForcingGermCovariance
