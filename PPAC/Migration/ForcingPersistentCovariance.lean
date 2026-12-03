/- Pinned PersistentCodes.ChainCode.same_covariance:270-286.
Use the actual condition permutation and literal tail fixation. All bounds
and indices belong to internal omega. No invariance of the code wellorder. -/
import PPAC.Migration.ForcingPersistentWorks

namespace PPAC.Migration.ForcingPersistentCovariance
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingProductSymmetry (orderFormula)
open ForcingPrincipalFilter (EqF)
open ForcingPersistentCodes (Same)
open ConstructionFractionOrder (NatLe)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem eqF_transport_iff (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (mul act : Fin k)
    {I K B w one pi ac d d' r r' sigma tau sigma' tau' : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) one)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) I K B w
      (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hpi : Permutation I pi)
    (hAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) pi (env act))
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) pi ac)
    (hdd : PureKuratowski.PairMember M d d' ac)
    (hr : Injection (env (rho 0)) I r) (hr' : Injection (env (rho 0)) I r')
    (hComp : CompositionGraph (env (rho 0)) pi r r')
    (hs : ForcingStabilizer.Action (env (rho 6)) (env act) sigma sigma')
    (ht : ForcingStabilizer.Action (env (rho 6)) (env act) tau tau') :
    EqF (orderFormula (rho 0) mul) env (env (rho 6)) d' r' sigma' tau' ↔
      EqF (orderFormula (rho 0) mul) env (env (rho 6)) d r sigma tau := by
  have hac := ForcingLocalTransport.part_permutation hc
  have hd := ForcingConditionGraphs.function_input hac.1.1 hdd
  have hd' := hac.1.2 d d' hdd
  have ho : ForcingCohenOrderAction.OrderPreserving ac := by
    obtain ⟨f,t,_,_,ht,_,_,hGraph⟩ := hc
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  obtain ⟨g,hg⟩ := ForcingPrincipalFilter.exists_principal hM (env (rho 3)) d
  obtain ⟨g',hg'⟩ := ForcingPrincipalFilter.exists_principal hM (env (rho 3)) d'
  have hImage := ForcingPrincipalFilter.principal_move hac ho hdd hg hg'
  have hRel : ∀ x y, ForcingMapConditions.MapRel (ForcingConditionAction.actFormula (0 : Fin 2) 1)
      (Source.SetLanguage.args2 (env (rho 6)) (env act)) x y ↔
      ForcingMapConditions.MapRel (ForcingConditionAction.actFormula (rho 6) act) env x y := by
    intro x y
    exact (ForcingConditionAction.relation_semantics _ _ _ x y).trans
      (ForcingConditionAction.relation_semantics env (rho 6) act x y).symm
  have hs' := (ForcingMapLaws.mapping_congr hRel sigma sigma').mp hs
  have ht' := (ForcingMapLaws.mapping_congr hRel tau tau').mp ht
  exact (ForcingPrincipalFilter.eqG_principal hM env rho mul hm hp hd' hr' hg').symm.trans
    ((ForcingLocalTransport.local_eq_transport_iff hM env rho mul act hp hpi hAct hc
      (ForcingPrincipalFilter.principal_filter hd hg) hImage hr hr' hComp hs' ht').trans
      (ForcingPrincipalFilter.eqG_principal hM env rho mul hm hp hd hr hg))

theorem same_covariance (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (mul act : Fin k)
    {I K B w G F mu pi inv c ai one q zero root vertices chain bound names a b ac d d' : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) one)
    (hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) I K B w G F mu pi inv c (env act) ai)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w (env (rho 0)) I (env mul) q zero root vertices chain)
    (ha : ForcingTailCodes.ChainCode (fun j => env (rho j)) G F bound w names chain a)
    (hb : ForcingTailCodes.ChainCode (fun j => env (rho j)) G F bound w names chain b)
    (hTail : ForcingTailCovariance.TailFixes w (env (rho 0)) pi chain)
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) pi ac)
    (hdd : PureKuratowski.PairMember M d d' ac) :
    Same (orderFormula (rho 0) mul) env (env (rho 6)) w chain d' a b ↔
      Same (orderFormula (rho 0) mul) env (env (rho 6)) w chain d a b := by
  obtain ⟨N,hN,hFixed⟩ := ForcingTailCovariance.tail_fixed hData hChain hTail (bound := bound)
  have hPoint : ∀ i vertex sigma tau r index U,
      (Project.FirstOrderSemantics.reduct M).mem i w → NatLe N i →
      PureKuratowski.PairMember M i vertex chain → PureKuratowski.PairMember M i sigma a →
      PureKuratowski.PairMember M i tau b → ConstructionComponentCarrier.Code vertex r index U →
      (EqF (orderFormula (rho 0) mul) env (env (rho 6)) d' r sigma tau ↔
       EqF (orderFormula (rho 0) mul) env (env (rho 6)) d r sigma tau) := by
    intro i vertex sigma tau r index U hi hNi hiv his hit hCode
    obtain ⟨va,hiva,hEa⟩ := ha.2 i sigma his
    obtain ⟨vb,hivb,hEb⟩ := hb.2 i tau hit
    have hva := ForcingConditionGraphs.function_unique hChain.1.1 hiv hiva
    have hvb := ForcingConditionGraphs.function_unique hChain.1.1 hiv hivb
    subst va; subst vb
    obtain ⟨hMove,hSigma⟩ := hFixed i vertex sigma hi hNi hiv hEa
    have hTau := (hFixed i vertex tau hi hNi hiv hEb).2
    obtain ⟨r0,index0,U0,r1,hCode0,hCode1,hr0,hr1,hComp⟩ := hMove
    obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
    obtain ⟨rfl,_,_⟩ := ConstructionComponentCarrier.code_injective hCode hCode1
    obtain ⟨hp,_,hpi,_,_,_,_,hAct,_,_⟩ := hData
    exact eqF_transport_iff hM env rho mul act hm hp hpi hAct hc hdd hr0.1 hr1.1 hComp hSigma hTau
  have hJoin : ∀ L, (Project.FirstOrderSemantics.reduct M).mem L w →
      ∃ J, (Project.FirstOrderSemantics.reduct M).mem J w ∧ NatLe N J ∧ NatLe L J := by
    intro L hL
    rcases ConstructionFractionOrder.nat_compare hM hw hN hL with he | hnl | hln
    · exact ⟨L,hL,Or.inl he,Or.inl rfl⟩
    · exact ⟨L,hL,Or.inr hnl,Or.inl rfl⟩
    · exact ⟨N,hN,Or.inl rfl,Or.inr hln⟩
  have ord := hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM)
  constructor
  · rintro ⟨L,hL,h⟩
    obtain ⟨J,hJ,hNJ,hLJ⟩ := hJoin L hL
    refine ⟨J,hJ,?_⟩
    intro i hi hJi
    obtain ⟨vertex,sigma,tau,r,index,U,hiv,his,hit,hCode,heq⟩ := h i hi (ZF.eqOrMem_trans (ord i hi) hLJ hJi)
    exact ⟨vertex,sigma,tau,r,index,U,hiv,his,hit,hCode,
      (hPoint i vertex sigma tau r index U hi (ZF.eqOrMem_trans (ord i hi) hNJ hJi) hiv his hit hCode).mp heq⟩
  · rintro ⟨L,hL,h⟩
    obtain ⟨J,hJ,hNJ,hLJ⟩ := hJoin L hL
    refine ⟨J,hJ,?_⟩
    intro i hi hJi
    obtain ⟨vertex,sigma,tau,r,index,U,hiv,his,hit,hCode,heq⟩ := h i hi (ZF.eqOrMem_trans (ord i hi) hLJ hJi)
    exact ⟨vertex,sigma,tau,r,index,U,hiv,his,hit,hCode,
      (hPoint i vertex sigma tau r index U hi (ZF.eqOrMem_trans (ord i hi) hNJ hJi) hiv his hit hCode).mpr heq⟩

-- Source works_covariance first transfers representation in each actual
-- principal quotient. Both complete presentations remain explicit here.
theorem represented_transport_iff (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {Hdom : Formula (k+1)} {env : Fin k → M.Carrier .set} {v : Fin 7 → M.Carrier .set}
    {I K B w G F mu pi inv c act ai mul one g gT q bound labels E root rootT
      oi objects S mi maps P Q pr oiT targets ST miT targetMaps PT Z prT appImage apps phi zero vertices chain names code d dT : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (v 0) mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (v 0) mul)
    (hData : ForcingProductCovariance.SystemData v I K B w G F mu pi inv c act ai)
    (hBound : ForcingSupportedNames.Supported v G bound)
    (hq : Injection (v 0) I q) (hFix : CompositionGraph (v 0) pi q q)
    (hg : ForcingPrincipalFilter.Principal (v 3) d g)
    (hgT : ForcingPrincipalFilter.Principal (v 3) dT gT)
    (hB : ForcingPersistentWorks.Bundle R Hdom env v I G F mul g q bound labels E root oi objects S mi maps P Q pr)
    (hBT : ForcingPersistentWorks.Bundle R Hdom env v I G F mul gT q bound labels E root oiT targets ST miT targetMaps PT Z prT)
    (hAppMap : ForcingSupportSize.MapsTo (v 4) appImage apps)
    (hFamily : ForcingEligibleReindex.Family R Hdom env v G F mul g gT q bound labels E pi act apps)
    (hPres : ForcingReindexSystem.PreservesAvailability (v 0) mul pi objects maps targets targetMaps apps)
    (hAll : ForcingComponentGluing.AllFiberMaps (v 0) I mul q objects maps root Q pr)
    (hAllT : ForcingComponentGluing.AllFiberMaps (v 0) I mul q targets targetMaps root Z prT)
    (hNat : ForcingGluedTransport.Naturality (v 0) I mul q pi objects maps targets targetMaps apps root Q Z pr prT phi)
    (hPhi : Injection Q Z phi)
    (hOnto : ∀ y, (Project.FirstOrderSemantics.reduct M).mem y Z →
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x Q ∧ PureKuratowski.PairMember M x y phi)
    (hRoot : ForcingComponentMove.Move (v 0) I mul q pi root rootT)
    (hStab : ConstructionComponentCofinal.EncodedCommon (v 0) I mul q root rootT)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w (v 0) I mul q zero root vertices chain)
    (hCode : ForcingTailCodes.ChainCode v G F bound w names chain code)
    (hTail : ForcingTailCovariance.TailFixes w (v 0) pi chain) :
    ForcingPersistentWorks.Represented R Hdom env v I G F mul q bound labels E root w chain dT code ↔
      ForcingPersistentWorks.Represented R Hdom env v I G F mul q bound labels E root w chain d code := by
  rw [ForcingPersistentWorks.represented_iff hM hgT hBT,ForcingPersistentWorks.represented_iff hM hg hB]
  have transfer : ∀ b bT, PureKuratowski.PairMember M b bT phi →
      (ForcingTailCodes.Represents R Hdom env v I G F mul gT q bound labels E targets targetMaps root prT w chain code bT ↔
       ForcingTailCodes.Represents R Hdom env v I G F mul g q bound labels E objects maps root pr w chain code b) := by
    intro b bT hbbT
    exact ForcingTailCovariance.represents_same_code hM hm hJ hData hBound hq hFix
      hB.1 hBT.1 hB.2.1 hBT.2.1 hAppMap hFamily hPres hAll hAllT hNat hPhi hRoot hStab hbbT hw hChain hCode hTail
  constructor
  · rintro ⟨bT,hbT,hRep⟩
    obtain ⟨b,hb,hbbT⟩ := hOnto bT hbT
    exact ⟨b,hb,(transfer b bT hbbT).mp hRep⟩
  · rintro ⟨b,hb,hRep⟩
    obtain ⟨bT,hbbT,_⟩ := hPhi.1.1.2 b hb
    exact ⟨bT,hPhi.1.2 b bT hbbT,(transfer b bT hbbT).mpr hRep⟩

end PPAC.Migration.ForcingPersistentCovariance
