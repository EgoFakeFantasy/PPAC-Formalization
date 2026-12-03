/- Pinned PersistentCodes.works_covariance:238-264. Construct both actual
principal presentations, Systems, app family and glued bijection at each condition.
The System proof uses the existing internal-L Choice route, never new ZF Choice. -/
import PPAC.Migration.ForcingPersistentCovariance

namespace PPAC.Migration.ForcingWorksCovariance
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo)
open ForcingPersistentWorks (Bundle Represented Works)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem represented_covariance_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names : Fin k) (rootT code : M.Carrier .set)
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
    (hpiHq : (Project.FirstOrderSemantics.reduct M).mem (env pi) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hFix : ForcingConditionGraphs.CompositionGraph (env (rho 0)) (env pi) (env q) (env q))
    (hRoot : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) (env root) rootT)
    (hStab : ConstructionComponentCofinal.EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) rootT)
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCode : ForcingTailCodes.ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) code)
    (hTail : ForcingTailCovariance.TailFixes (env w) (env (rho 0)) (env pi) (env chain))
    {ac d dT : M.Carrier .set}
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) ac)
    (hdd : PureKuratowski.PairMember M d dT ac) :
    Represented (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) dT code ↔
      Represented (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d code := by
  have hDataCopy := hData
  obtain ⟨hp,hG,hpi,_,_,_,_,_,_,hFilter⟩ := hDataCopy
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
  have hPowerBound := (ForcingLabelBound.bound_iff hM hLabels).mpr hLabelBound
  have hac := ForcingLocalTransport.part_permutation hc
  have hd := ForcingConditionGraphs.function_input hac.1.1 hdd
  have hdT := hac.1.2 d dT hdd
  have ho : ForcingCohenOrderAction.OrderPreserving ac := by
    obtain ⟨f,t,_,_,ht,_,_,hGraph⟩ := hc
    exact ForcingCohenOrderAction.graph_order hp.2.2.1 ht hGraph
  obtain ⟨g,oi,objects,S,mi,maps,P,Q,pr,hg,hB⟩ := ForcingPersistentWorks.assemble_principal hM env rho
    I K B w one G F mul q bound labels E root hm hp hd
  obtain ⟨gT,oiT,targets,ST,miT,targetMaps,PT,Z,prT,hgT,hBT⟩ := ForcingPersistentWorks.assemble_principal hM env rho
    I K B w one G F mul q bound labels E root hm hp hdT
  have hST : ST = S := (ModelTransfer.extensionality hM).eq_of_same_members ST S
    (fun z => (hBT.2.2.1 z).trans (hB.2.2.1 z).symm)
  subst ST
  have hgf := ForcingPrincipalFilter.principal_filter hd hg
  have hgTf := ForcingPrincipalFilter.principal_filter hdT hgT
  have hImage := ForcingPrincipalFilter.principal_move hac ho hdd hg hgT
  have hSys := ForcingEligibleSystem.system_of_families hM hChoice env rho G F mul
    hw hMu hI hSmallD hMergers hRow hm hp hG hFilter hLabelMap hTop hLabels hLabelBound
    hgf hq hA hHq hE hB.2.1 hB.2.2.1 hB.2.2.2.2.1
  have hTSys := ForcingEligibleSystem.system_of_families hM hChoice env rho G F mul
    hw hMu hI hSmallD hMergers hRow hm hp hG hFilter hLabelMap hTop hLabels hLabelBound
    hgTf hq hA hHq hE hBT.2.1 hBT.2.2.1 hBT.2.2.2.2.1
  have hAppExists : ∃ image apps, MapsTo (env (rho 4)) image apps ∧
      ForcingEligibleReindex.Family (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
        env (fun j => env (rho j)) (env G) (env F) (env mul) g gT (env q) (env bound)
        (env labels) (env E) (env pi) (env act) apps := by
    have ht := fun r hr => ForcingEligibleReindex.exists_row hM env rho G F mul act hm hData hw hSmall hNormal
      hLabelMap hTop hLabels hPowerBound hc hgf hImage hq hA hHq hpiHq hE (r := r) hr
    simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using
      (ForcingEligibleReindex.exists_family_over (M := M) hM (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
        (Fin.lastCases gT (Fin.lastCases g env)) (fun j => j.castSucc.castSucc) (fun j => (rho j).castSucc.castSucc)
        G.castSucc.castSucc F.castSucc.castSucc mul.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1))
        q.castSucc.castSucc bound.castSucc.castSucc labels.castSucc.castSucc E.castSucc.castSucc pi.castSucc.castSucc act.castSucc.castSucc
        (by simpa only [Fin.lastCases_castSucc] using hp.2.2.2.1)
        (by
          intro r hr
          have hr' : (Project.FirstOrderSemantics.reduct M).mem r (env (rho 4)) := by
            simpa only [Fin.lastCases_castSucc] using hr
          simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using ht r hr'))
  obtain ⟨appImage,apps,hAppMap,hFamily⟩ := hAppExists
  have hApps := ForcingEligibleReindex.apps_of_family hM hp.2.2.2.1 hB.2.1 hBT.2.1 hAppMap hFamily
  have hNatural := ForcingEligibleReindex.natural_of_family hM hp.2.2.2.1 hB.1 hBT.1 hB.2.1 hBT.2.1
    hB.2.2.1 hB.2.2.2.2.1 hBT.2.2.2.2.1 hFamily
  have hv : ConstructionComponentCarrier.EncodedVertex (env (rho 0)) (env I) (env mul) (env q) (env root) := by
    obtain ⟨r,a,U,s,b,V,hc,_,hv,_,_⟩ := hStab
    exact ⟨r,a,U,hc,hv⟩
  obtain ⟨rootT',X,XT,P',Q',pr',PT',Z',prT',f,b,c',phi,hMove',hX,hXT,hGl,hGlT,hFM,hb,hc',hRootMap,hPhi,hOnto,hNat⟩ :=
    ForcingComponentRebase.exists_transport hM hm hJ hpi hFix hp.2.2.2.1 hB.1 hBT.1 hB.2.2.1
      hB.2.2.2.1 hBT.2.2.2.1 hSys hTSys hAppMap hApps hNatural hv hRoot hStab
  have hPres : ForcingReindexSystem.PreservesAvailability (env (rho 0)) (env mul) (env pi) objects maps targets targetMaps apps :=
    fun _ _ _ _ _ _ _ _ hR hr hT ha hxy hn =>
      ForcingReindexSystem.available_iff hM hm hpi hp.2.2.2.1 hB.1 hBT.1 hB.2.2.1
        hB.2.2.2.1 hBT.2.2.2.1 hSys hTSys hAppMap hApps hNatural hR hr hT ha hxy hn
  exact ForcingPersistentCovariance.represented_transport_iff hM hm hJ hData hBound hq hFix hg hgT
    ⟨hB.1,hB.2.1,hB.2.2.1,hB.2.2.2.1,hB.2.2.2.2.1,hGl.1,hGl.2.1,hGl.2.2.1,hGl.2.2.2.1⟩
    ⟨hBT.1,hBT.2.1,hBT.2.2.1,hBT.2.2.2.1,hBT.2.2.2.2.1,hGlT.1,hGlT.2.1,hGlT.2.2.1,hGlT.2.2.2.1⟩
    hAppMap hFamily hPres hGl.2.2.2.2.1 hGlT.2.2.2.2.1 hNat hPhi hOnto hRoot hStab hw hChain hCode hTail

theorem works_covariance_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names : Fin k) (rootT code : M.Carrier .set)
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
    (hpiHq : (Project.FirstOrderSemantics.reduct M).mem (env pi) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hFix : ForcingConditionGraphs.CompositionGraph (env (rho 0)) (env pi) (env q) (env q))
    (hRoot : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) (env root) rootT)
    (hStab : ConstructionComponentCofinal.EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) rootT)
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCode : ForcingTailCodes.ChainCode (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) code)
    (hTail : ForcingTailCovariance.TailFixes (env w) (env (rho 0)) (env pi) (env chain))
    {ac d dT : M.Carrier .set}
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) ac)
    (hdd : PureKuratowski.PairMember M d dT ac) :
    Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) dT code ↔
      Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d code := by
  have hac := ForcingLocalTransport.part_permutation hc
  have ho : ForcingCohenOrderAction.OrderPreserving ac := by
    obtain ⟨f,t,_,_,ht,_,_,hGraph⟩ := hc
    exact ForcingCohenOrderAction.graph_order hData.1.2.2.1 ht hGraph
  have transfer := fun (e eT : M.Carrier .set) (heeT : PureKuratowski.PairMember M e eT ac) =>
    represented_covariance_at hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names rootT code hm hJ hData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hA hHq hpiHq hE hFix hRoot hStab hChain hCode hTail hc heeT
  constructor
  · intro h e he hde
    obtain ⟨eT,heeT,_⟩ := hac.1.1.2 e he
    exact (transfer e eT heeT).mp (h eT (hac.1.2 e eT heeT) ((ho e d eT dT heeT hdd).mpr hde))
  · intro h eT heT hdTeT
    obtain ⟨e,he,heeT⟩ := hac.2.2 eT heT
    exact (transfer e eT heeT).mpr (h e he ((ho e d eT dT heeT hdd).mp hdTeT))

/-- Source ConditionCodeSelection.selected_covariance:64-80, with the same
code order on both sides. Only conditions are transported. -/
theorem selected_of_covariance
    {L W : M.Carrier .set → M.Carrier .set → Prop}
    {EqAt : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop}
    {P A order code ac d dT : M.Carrier .set}
    (hp : ForcingConditionGraphs.Permutation P ac)
    (ho : ∀ p q pT qT, PureKuratowski.PairMember M p pT ac →
      PureKuratowski.PairMember M q qT ac → (L pT qT ↔ L p q))
    (hw : ∀ p pT a, PureKuratowski.PairMember M p pT ac →
      (Project.FirstOrderSemantics.reduct M).mem a A → (W pT a ↔ W p a))
    (he : ∀ p pT a b, PureKuratowski.PairMember M p pT ac →
      (Project.FirstOrderSemantics.reduct M).mem a A →
      (Project.FirstOrderSemantics.reduct M).mem b A → (EqAt pT a b ↔ EqAt p a b))
    (ha : (Project.FirstOrderSemantics.reduct M).mem code A)
    (hdd : PureKuratowski.PairMember M d dT ac) :
    ForcingPersistentSelection.Selected L W EqAt P A order code dT ↔
      ForcingPersistentSelection.Selected L W EqAt P A order code d := by
  constructor
  · intro h
    refine ⟨(hw d dT code hdd ha).mp h.1,?_⟩
    intro e heP hed b hb hba hbad
    obtain ⟨eT,heeT,_⟩ := hp.1.1.2 e heP
    exact h.2 eT (hp.1.2 e eT heeT) ((ho e d eT dT heeT hdd).mpr hed) b hb hba
      ⟨(hw e eT b heeT hb).mpr hbad.1,(he e eT code b heeT ha hb).mpr hbad.2⟩
  · intro h
    refine ⟨(hw d dT code hdd ha).mpr h.1,?_⟩
    intro eT heTP heTdT b hb hba hbad
    obtain ⟨e,heP,heeT⟩ := hp.2.2 eT heTP
    exact h.2 e heP ((ho e d eT dT heeT hdd).mp heTdT) b hb hba
      ⟨(hw e eT b heeT hb).mp hbad.1,(he e eT code b heeT ha hb).mp hbad.2⟩

theorem selected_covariance_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order : Fin k) (rootT code : M.Carrier .set)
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
    (hpiHq : (Project.FirstOrderSemantics.reduct M).mem (env pi) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hFix : ForcingConditionGraphs.CompositionGraph (env (rho 0)) (env pi) (env q) (env q))
    (hRoot : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env pi) (env root) rootT)
    (hStab : ConstructionComponentCofinal.EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) rootT)
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hCodeMem : (Project.FirstOrderSemantics.reduct M).mem code (env codes))
    (hTail : ForcingTailCovariance.TailFixes (env w) (env (rho 0)) (env pi) (env chain))
    {ac d dT : M.Carrier .set}
    (hc : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env pi) ac)
    (hdd : PureKuratowski.PairMember M d dT ac) :
    ForcingPersistentSelection.Selected (fun p q => ForcingPowerName.Subset q p)
      (Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain)) (ForcingPersistentCodes.Same (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env chain)) (env (rho 3)) (env codes) (env order) code dT ↔
    ForcingPersistentSelection.Selected (fun p q => ForcingPowerName.Subset q p)
      (Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain)) (ForcingPersistentCodes.Same (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env chain)) (env (rho 3)) (env codes) (env order) code d := by
  have hac := ForcingLocalTransport.part_permutation hc
  have ho : ForcingCohenOrderAction.OrderPreserving ac := by
    obtain ⟨f,t,_,_,ht,_,_,hGraph⟩ := hc
    exact ForcingCohenOrderAction.graph_order hData.1.2.2.1 ht hGraph
  apply selected_of_covariance hac ho
  · intro p pT a hpp ha
    exact works_covariance_at hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names rootT a hm hJ hData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hA hHq hpiHq hE hFix hRoot hStab hChain ((hCarrier a).mp ha) hTail hc hpp
  · intro p pT a b hpp ha hb
    exact ForcingPersistentCovariance.same_covariance hM env rho mul act hm hData hw hChain
      ((hCarrier a).mp ha) ((hCarrier b).mp hb) hTail hc hpp
  · exact hCodeMem
  · exact hdd

end PPAC.Migration.ForcingWorksCovariance
