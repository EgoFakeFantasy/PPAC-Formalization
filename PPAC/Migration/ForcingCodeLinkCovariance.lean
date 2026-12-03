/- Pinned QuotientActions.links_permute:469 and tail_eq_permute:487.
Direct consumers: GermSelectors.preliminary_permute:143. Reuse actual tail
fixation, EqF transport, moved arrows and supporting-root reflection. -/
import PPAC.Migration.ForcingCodeLinkClosure
import PPAC.Migration.ForcingTailGroup
import PPAC.Migration.ForcingLabelSystem

namespace PPAC.Migration.ForcingCodeLinkCovariance
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (Injection)
open ConstructionComponentCarrier (Code)
open ConstructionComponentCofinal (Chain EncodedArrow)
open ForcingPrincipalFilter (EqF)
open ForcingCodeLinks (Links)
open ConstructionFractionOrder (NatLe)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private theorem join (hM : FirstOrder.Theory.Models M nativeZF) {w N L : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hN : (Project.FirstOrderSemantics.reduct M).mem N w)
    (hL : (Project.FirstOrderSemantics.reduct M).mem L w) :
    ∃ J, (Project.FirstOrderSemantics.reduct M).mem J w ∧ NatLe N J ∧ NatLe L J := by
  rcases ConstructionFractionOrder.nat_compare hM hw hN hL with he | hnl | hln
  · exact ⟨L,hL,Or.inl he,Or.inl rfl⟩
  · exact ⟨L,hL,Or.inr hnl,Or.inl rfl⟩
  · exact ⟨N,hN,Or.inl rfl,Or.inr hln⟩

theorem links_permute_over (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mu pi inv c ai one mul act q zero root vertices chain bound names ac d movedD vertex movedVertex tau movedTau : Fin k) (a : M.Carrier .set)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env pi) (env inv) (env c) (env act) (env ai))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (ha : ForcingTailCodes.ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) a)
    (hTail : ForcingTailCovariance.TailFixes (env w) (env (rho 0)) (env pi) (env chain))
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) (env ac))
    (hdd : PureKuratowski.PairMember M (env d) (env movedD) (env ac))
    (hMove : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) (env vertex) (env movedVertex))
    (hTau : ForcingStabilizer.Action (env (rho 6)) (env act) (env tau) (env movedTau))
    (hLinks : Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) (env d) (env vertex) (env tau) a) :
    Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) (env movedD) (env movedVertex) (env movedTau) a := by
  obtain ⟨L,hL,hFixed⟩ := ForcingTailCovariance.tail_fixed hData hChain hTail (bound := env bound)
  have hMoveCopy := hMove
  obtain ⟨r,idx,U,r',hv,hv',hr,hr',hComp⟩ := hMoveCopy
  obtain ⟨s,idxS,US,hvS,N,hN,hLinks⟩ := hLinks
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hv hvS
  obtain ⟨J,hJ,hNJ,hLJ⟩ := join hM hw hN hL
  refine ⟨r',idx,U,hv',J,hJ,?_⟩
  intro i hi hJi
  have ord := hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) i hi
  obtain ⟨vi,sigma,n,hvi,hsi,hArrow,heq⟩ := hLinks i hi (ZF.eqOrMem_trans ord hNJ hJi)
  obtain ⟨vi',hvi',hEntry⟩ := ha.2 i sigma hsi
  have hev := ForcingConditionGraphs.function_unique hChain.1.1 hvi hvi'
  subst vi'
  obtain ⟨hFixedVertex,hSigma⟩ := hFixed i vi sigma hi (ZF.eqOrMem_trans ord hLJ hJi) hvi hEntry
  obtain ⟨hp,_,hpi,_,_,_,_,hAct,_,_⟩ := hData
  exact ⟨vi,sigma,n,hvi,hsi,ForcingComponentMove.move_arrow hMove hFixedVertex hArrow,
    (ForcingPersistentCovariance.eqF_transport_iff hM env rho mul act hm hp hpi hAct hc hdd hr.1 hr'.1 hComp hSigma hTau).mpr heq⟩

theorem tail_eq_permute_over (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul pi inv c act ai q Aq zero root vertices chain group ac d movedD r idx U : Fin k) (tau sigma : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJoins : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) (env pi) (env inv) (env c) (env act) (env ai))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hGroup : ForcingTailGroup.TailGroup (env w) (env (rho 0)) (env G) (env chain) (env group))
    (hMember : (Project.FirstOrderSemantics.reduct M).mem (env pi) (env group))
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) (env ac))
    (hdd : PureKuratowski.PairMember M (env d) (env movedD) (env ac))
    (hCode : Code (env root) (env r) (env idx) (env U))
    (hTau : ForcingSupportedNames.Supported (fun j => env (rho j)) (env group) tau)
    (hSigma : ForcingSupportedNames.Supported (fun j => env (rho j)) (env group) sigma)
    (he : EqF (orderFormula (rho 0) mul) env (env (rho 6)) (env d) (env r) tau sigma) :
    EqF (orderFormula (rho 0) mul) env (env (rho 6)) (env movedD) (env r) tau sigma := by
  have hTail := ((hGroup (env pi)).mp hMember).2
  obtain ⟨hp,hG,hpi,_,_,_,_,hAct,_,hF⟩ := hData
  obtain ⟨_,movedRoot,hMove,_⟩ := ForcingTailGroup.fixes_mem_stabilizer hM hm hJoins hq hAq hpi hChain hTail
  have hMoveCopy := hMove
  obtain ⟨r0,idx0,U0,rT,hCode0,hCodeT,hr0,hrT,hComp⟩ := hMoveCopy
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
  have hMap := (ForcingProductFamily.mapRel_action (fun j => env (rho j)) (env pi) (env act)).mpr hAct
  have heT := (ForcingPersistentCovariance.eqF_transport_iff hM env rho mul act hm hp hpi hAct hc hdd hr0.1 hrT.1 hComp
    (hTau (env pi) hMember (env act) hMap) (hSigma (env pi) hMember (env act) hMap)).mpr he
  have hTailCopy := hTail
  obtain ⟨N,vN,rN,idxN,UN,AN,hN,hNv,hCodeN,hAN,hFixN⟩ := hTailCopy
  obtain ⟨J,hJ,hNJ,hZJ⟩ := join hM hw hN (ForcingConditionGraphs.function_input hChain.1.1 hChain.2.1)
  obtain ⟨vJ,hJv,_⟩ := hChain.1.1.2 J hJ
  obtain ⟨n,hArrow⟩ := hChain.2.2.1 (env zero) J (env root) vJ hZJ hChain.2.1 hJv
  have hArrowCopy := hArrow
  obtain ⟨r0,idx0,U0,rJ,idxJ,UJ,hCode0,hCodeJ,_,hrJ,hArr⟩ := hArrowCopy
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
  obtain ⟨AJ,hAJ⟩ := ForcingLabelSystem.exists_range hM hrJ.1
  obtain ⟨HJ,hHJ⟩ := ForcingLabelPermutations.exists_fixing hM (env G) AJ
  have hFixJ := ForcingTailGroup.fixes_later hChain hNJ hNv hJv hCodeN hCodeJ hAN hAJ hFixN
  have hSelf : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) vJ vJ :=
    ⟨rJ,idxJ,UJ,rJ,hCodeJ,hCodeJ,hrJ,hrJ,ForcingComponentMove.root_fixed hpi hrJ.1 hAJ hFixJ⟩
  have hMovedArrow := ForcingComponentMove.move_arrow hMove hSelf hArrow
  obtain ⟨rT',idxT',UT',rJ',idxJ',UJ',hCodeT',hCodeJ',_,_,hMovedArr⟩ := hMovedArrow
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCodeT hCodeT'
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCodeJ hCodeJ'
  have hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset HJ (env group) := by
    intro g hg
    obtain ⟨hgG,hgFix⟩ := (hHJ g).mp hg
    exact (hGroup g).mpr ⟨hgG,J,vJ,rJ,idxJ,UJ,AJ,hJ,hJv,hCodeJ,hAJ,hgFix⟩
  have hTauJ : ForcingSupportedNames.Supported (fun j => env (rho j)) HJ tau :=
    fun g hg A hA => hTau g (hSub g hg) A hA
  have hSigmaJ : ForcingSupportedNames.Supported (fun j => env (rho j)) HJ sigma :=
    fun g hg A hA => hSigma g (hSub g hg) A hA
  have hd' := (ForcingLocalTransport.part_permutation hc).1.2 (env d) (env movedD) hdd
  obtain ⟨zT,hzT,heT⟩ := heT
  obtain ⟨zJ,hzJ⟩ := ForcingSupportingRoot.exists_code hM (env movedD) rJ
  have heJ := ForcingOrdinalRoot.eq_at_root hM hChoice env rho G F mul hw hMu hI hSmall hMergers hRow hm hp hG hF
    hrJ.1 hAJ hHJ hrT.1 ⟨n,hrT.2.2.1 n hMovedArr.1,hMovedArr.2.1⟩ ((hp.2.2.1 (env movedD)).mp hd') hzT hzJ hTauJ hSigmaJ heT
  obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM (env movedD) (env r)
  exact ⟨z,hz,ForcingAtomicBasic.eq_mono hM
    (ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2)
    (ForcingSupportingRoot.code_mem hp ((hp.2.2.1 (env movedD)).mp hd') hr0.1 hz)
    ((ForcingProductSymmetry.orderFormula_semantics env (rho 0) mul z zJ).mpr ((ForcingSupportingRoot.code_le hz hzJ).mpr
      ⟨fun _ h => h,n,hr0.2.2.1 n hArr.1,hArr.2.1⟩)) heJ⟩

end PPAC.Migration.ForcingCodeLinkCovariance
