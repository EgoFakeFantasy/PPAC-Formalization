/- Pinned GermSelectors.OrdinalCount:161 and preliminary_total:167–179.
The same actual Selected relation, rank history/type and fixed ordinal table
are consumed. The retained generic count premise is discharged by ForcingConcreteGermDensity.
No external standardness bound is imposed on ordinals or Cohen conditions. -/
import PPAC.Migration.ForcingGermPreliminary

namespace PPAC.Migration.ForcingGermDensity
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingPrincipalFilter (EqF)
open ForcingCheckName (Checked)
open ForcingSupportSize (Injection)
open ConstructionComponentCofinal (Chain EncodedCommon)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def OrdinalCount (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (mul w top selection r labelSet : Fin k) (d : M.Carrier .set) : Prop :=
  ∀ e, ForcingCohenConditions.Condition (env (rho 2)) (env w) e →
    ForcingPowerName.Subset d e → ∀ theta ntheta,
      ForcingRawRank.Ordinal theta → Checked (env top) theta ntheta →
      EqF (orderFormula (rho 0) mul) env (env (rho 6)) e (env r) (env selection) ntheta →
      (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) (env labelSet) theta

def ordinalCount {k m : Nat} (rho : Fin 7 → Fin k)
    (mul w top selection r labelSet : Fin k) (base : Fin k → Fin m) (d : Fin m) : Project.Formula 1 m :=
  let up : Fin m → Fin (m+3) := fun i => i.succ.succ.succ
  .forallE (.forallE (.forallE
    (.imp (ProjectSyntax.encode id (ForcingCohenConditions.condition (up (base (rho 2))) (up (base w)) 2))
    (.imp (Project.Formula.subset (.bound (up d)) (.bound 2))
    (.imp (ProjectSyntax.encode id (OrdinalSyntax.ordinal 1))
    (.imp (ProjectSyntax.encode id (ForcingCheckName.checkName (up (base top)) 1 0))
    (.imp (ForcingPrincipalFilter.eqF (orderFormula (rho 0) mul) (fun i => up (base i)) (up (base (rho 6))) 2 (up (base r)) (up (base selection)) 0)
      (Project.Formula.equinumerous PureKuratowskiProject.convention (.bound (up (base labelSet))) (.bound 1)))))))))

theorem ordinalCount_freeClosed {k m : Nat} (rho : Fin 7 → Fin k)
    (mul w top selection r labelSet : Fin k) (base : Fin k → Fin m) (d : Fin m) :
    (ordinalCount rho mul w top selection r labelSet base d).FreeClosed := by
  simp -implicitDefEqProofs [ordinalCount,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
    ForcingPrincipalFilter.eqF_freeClosed]

theorem ordinalCount_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k m : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m) (rho : Fin 7 → Fin k)
    (mul w top selection r labelSet : Fin k) (base : Fin k → Fin m) (d : Fin m) :
    Project.Formula.satisfies env (ordinalCount rho mul w top selection r labelSet base d) ↔
      OrdinalCount hM (fun i => env.bound (base i)) rho mul w top selection r labelSet (env.bound d) := by
  simp only [ordinalCount,OrdinalCount,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_subset_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingCohenConditions.condition_semantics (M := M),ForcingRawRank.ordinal_semantics (M := M),
    ForcingCheckName.checkName_semantics (M := M),ForcingPrincipalFilter.eqF_semantics hM,
    Project.Formula.satisfies_equinumerous_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),Project.Term.eval_bound]
  constructor
  · intro h e he hde theta ntheta ht hn hf
    exact h e theta ntheta he hde ht hn hf
  · intro h e theta ntheta he hde ht hn hf
    exact h e he hde theta ntheta ht hn hf

theorem ordinal_native {theta : M.Carrier .set} (h : ForcingRawRank.Ordinal theta) :
    (Project.FirstOrderSemantics.reduct M).IsOrdinal theta := by
  simp only [ForcingRawRank.Ordinal,OrdinalSyntax.ordinal,OrdinalSyntax.transitiveSet,
    OrdinalSyntax.linear,OrdinalSyntax.irreflexive,OrdinalSyntax.membershipTransitive,
    OrdinalSyntax.comparable,OrdinalSyntax.wellFounded,OrdinalSyntax.minimalExists,
    OrdinalSyntax.setMinimal,RestrictionSyntax.subset,MinimalPredicates.inhabited,
    Source.Formula.Realize,Source.Formula.neg,Fin.lastCases_last,Fin.lastCases_castSucc] at h
  obtain ⟨ht,⟨hi,htr,hcmp⟩,hleast⟩ := h
  refine ⟨(fun x hx y hy => ht x y hx hy),⟨⟨hi,fun x hx y hy z hz hxy hyz => htr x y z hx hy hz ⟨hxy,hyz⟩,?_⟩,?_⟩⟩
  · intro x hx y hy
    rcases hcmp x y hx hy with he | hxy | hyx
    · exact Or.inl (he ▸ fun _ => Iff.rfl)
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inr hyx)
  · intro b hb hne
    obtain ⟨x,hx,hmin⟩ := hleast b ⟨hb,hne⟩
    refine ⟨x,hx,?_⟩
    intro y hy
    rcases hcmp x y (hb x hx) (hb y hy) with he | hxy | hyx
    · exact Or.inl (he ▸ fun _ => Iff.rfl)
    · exact Or.inr hxy
    · exact False.elim (hmin y hy hyx)

theorem total_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names codes order ranks selection group r rootIndex rootU rootA rootH labelSet : Fin k)
    (rankBound tab vertex label d : M.Carrier .set)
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
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hRootA : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env rootA))
    (hRootH : ForcingLabelPermutations.Fixing (env G) (env rootA) (env rootH))
    (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env rootH) (env group))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env ranks) (env (rho 6)) (env selection))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hRank : ForcingRawRank.Rank (env selection) rankBound)
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) rankBound tab)
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) d)
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) vertex)
    (hj : (Project.FirstOrderSemantics.reduct M).mem label (env labelSet))
    (hCount : OrdinalCount hM env rho mul w top selection r labelSet d) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset d e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) vertex tau ∧
      ForcingGermPreliminary.PreliminaryAt hM env rho I G F mul q bound labels E root w chain codes order ranks selection top labelSet r rankBound tab e vertex label tau := by
  let R := ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order
  have hr := (ForcingTailGroup.root_vertex hChain hRoot).1
  obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM d (env r)
  obtain ⟨rank,hrank,e,ze,theta,ntheta,he,hde,hze,htheta,hbound,hntheta,hForce⟩ :=
    ForcingCohenRankConsumers.orderType_decide hM hChoice env rho G F mul I w R id
      hw hMu hI hSmall hMergers hRow hm hp hG hF hr hRootA hRootH hTop hOrder hRanks hSelection hType hIncl hd hz
  have heq := ForcingRawRank.unique_rank hM hrank hRank
  have hbound' : theta = rankBound ∨ (Project.FirstOrderSemantics.reduct M).mem theta rankBound := heq ▸ hbound
  have hEq : EqF (orderFormula (rho 0) mul) env (env (rho 6)) e (env r) (env selection) ntheta := ⟨ze,hze,hForce⟩
  have hElig : ForcingOrdinalTable.Eligible hM (env labelSet) rankBound theta :=
    ⟨ordinal_native htheta,hbound',hCount e he hde theta ntheta htheta hntheta hEq⟩
  obtain ⟨f,hBij,hIndices⟩ := ForcingOrdinalTable.indices_bijection hM hTable hElig
  obtain ⟨beta,hbeta,hjbeta⟩ := hBij.1.1.2.2 label hj
  obtain ⟨nbeta,hnbeta⟩ := ForcingCheckName.exists_checked hM (env top) beta
  obtain ⟨g,zg,a,na,hg,heg,hzg,ha,han,hRa,hRankEq⟩ :=
    ForcingCohenRankConsumers.member_rank hM hChoice env rho G F mul I w R id
      hw hMu hI hSmall hMergers hRow hm hp hG hF hr hRootA hRootH hTop hSelection hFamily hIncl
      (ForcingCodeSelection.monotone hM env rho I G F mul q bound labels E root w chain codes order) he hze hntheta hnbeta hbeta hForce
  have hSel := (ForcingCodeSelection.mapRel_relation hM env rho I G F mul q bound labels E root w chain codes order a g).mp hRa
  have hgP := (hp.2.2.1 g).mpr hg
  obtain ⟨tau,hEntry,hLinks⟩ := ForcingCodeLinkClosure.working_linked_at hM hChoice env rho
    w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex g a
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain
    hgP ((hCarrier a).mp ha) hSel.1 hCommon
  have hHS : ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env tau := by
    obtain ⟨_,_,_,_,_,_,_,_,hLocal⟩ := hEntry
    exact (ForcingPairUnion.domain_semantics env rho G F tau).mpr hLocal.1.1
  exact ⟨g,tau,hg,(fun x hx => heg x (hde x hx)),hEntry,
    hj,hHS,theta,a,na,ntheta,beta,nbeta,hElig,ha,han,(hIndices label beta).mpr hjbeta,hntheta,hnbeta,hSel,
    ForcingPrincipalFilter.eqF_mono hM env rho mul hm hp hgP hr heg hEq,⟨zg,hzg,hRankEq⟩,hLinks⟩


theorem existing_dense_selected (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w one G F mul q bound labels E root zero vertices chain names codes order : Fin k) (d a : M.Carrier .set)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hd : (Project.FirstOrderSemantics.reduct M).mem d (env (rho 3)))
    (ha : (Project.FirstOrderSemantics.reduct M).mem a (env codes))
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d a) :
    ∃ e, (Project.FirstOrderSemantics.reduct M).mem e (env (rho 3)) ∧ ForcingPowerName.Subset d e ∧
      ∃ b, (Project.FirstOrderSemantics.reduct M).mem b (env codes) ∧
        ForcingCodeSelection.IsSelected env rho I G F mul q bound labels E root w chain codes order b e ∧
        ForcingPersistentCodes.Same (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env chain) e a b := by
  have hAll := ForcingPersistentWorks.selection_models rho I K B w one G F mul q bound labels E root zero vertices chain names codes order hM
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM),SetTheory.Structure.satisfiesSentence_iff] at hAll
  have h := (Project.Formula.satisfies_forallClosure_iff (ℳ := Project.FirstOrderSemantics.reduct M) (fun _ => d) _).mp (hAll (fun _ => d)) env
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,
    Project.Formula.satisfies_isSetCodedWellOrder_iff (KuratowskiZF.interpretation hM),Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingDiagramPoset.leftCancelMonoid_semantics (M := M),ForcingProductFamily.presentation_semantics (M := M),
    ConstructionComponentCofinal.chain_semantics hM,ForcingTailCodes.carrier_semantics hM] at h
  have supplied := h hm hp hw hChain hCarrier hOrder
  simp only [ForcingPersistentSelection.conclusion,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    ForcingPersistentSelection.rel2_semantics,ForcingPersistentSelection.rel3_semantics,
    ForcingPersistentSelection.selected_semantics hM] at supplied
  have dense := supplied.2.2 d a hd ha
  simp only [ForcingPersistentSelection.Selected,ForcingPersistentWorks.lower_semantics,
    ForcingPersistentWorks.working_semantics hM,ForcingPersistentWorks.equalAt_semantics hM] at dense
  exact dense hWorks

theorem onto_at (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul top labels bound E q zero root vertices chain names codes order ranks selection group r rootIndex rootU rootA rootH labelSet : Fin k)
    (rankBound tab vertex d a tau : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G)) (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hRoot : ConstructionComponentCarrier.Code (env root) (env r) (env rootIndex) (env rootU))
    (hRootA : ForcingStabilizerTransport.Image (env r) (env (rho 0)) (env rootA))
    (hRootH : ForcingLabelPermutations.Fixing (env G) (env rootA) (env rootH))
    (hIncl : (Project.FirstOrderSemantics.reduct M).MemberSubset (env rootH) (env group))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env ranks) (env (rho 6)) (env selection))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hType : ForcingOrdinalFixed.Fixed (fun j => env (rho j)) (env G) (env F) (env group) (env selection))
    (hRank : ForcingRawRank.Rank (env selection) rankBound)
    (hTable : ForcingOrdinalTable.Table hM (env labelSet) rankBound tab)
    (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) d)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a (env codes))
    (hHS : ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env tau)
    (hWorks : ForcingPersistentWorks.Works (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env I) (env G) (env F) (env mul) (env q) (env bound) (env labels) (env E) (env root) (env w) (env chain) d a)
    (hLinks : ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) d vertex tau a)
    (hCount : OrdinalCount hM env rho mul w top selection r labelSet d) :
    ∃ e label, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset d e ∧
      ForcingGermPreliminary.PreliminaryAt hM env rho I G F mul q bound labels E root w chain codes order ranks selection top labelSet r rankBound tab e vertex label tau := by
  let R := ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order
  have hr := (ForcingTailGroup.root_vertex hChain hRoot).1
  have hdP := (hp.2.2.1 d).mpr hd
  obtain ⟨e,heP,hde,b,hb,hSel,hSame⟩ := existing_dense_selected hM env rho
    I K B w one G F mul q bound labels E root zero vertices chain names codes order d a hm hp hw hChain hCarrier hOrder hdP ha hWorks
  have he := (hp.2.2.1 e).mp heP
  have hLinksE := ForcingCodeLinks.links_same hM env rho mul hm hp hw hChain heP ((hCarrier a).mp ha).1
    (ForcingCodeLinks.links_mono hM env rho mul hm hp heP hde hLinks) hSame
  obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM e (env r)
  obtain ⟨rank,hrank,f,zf,theta,ntheta,hf,hef,hzf,htheta,hbound,hntheta,hForce⟩ :=
    ForcingCohenRankConsumers.orderType_decide hM hChoice env rho G F mul I w R id
      hw hMu hI hSmall hMergers hRow hm hp hG hF hr hRootA hRootH hTop hOrder hRanks hSelection hType hIncl he hz
  have heq := ForcingRawRank.unique_rank hM hrank hRank
  have hbound' : theta = rankBound ∨ (Project.FirstOrderSemantics.reduct M).mem theta rankBound := heq ▸ hbound
  have hEq : EqF (orderFormula (rho 0) mul) env (env (rho 6)) f (env r) (env selection) ntheta := ⟨zf,hzf,hForce⟩
  have hElig : ForcingOrdinalTable.Eligible hM (env labelSet) rankBound theta :=
    ⟨ordinal_native htheta,hbound',hCount f hf (fun x hx => hef x (hde x hx)) theta ntheta htheta hntheta hEq⟩
  have hSelF := ForcingCodeSelection.isSelected_mono hef hSel
  obtain ⟨nb,hnb,_⟩ := hRanks.1.2 b hb
  have hRb := (ForcingCodeSelection.mapRel_relation hM env rho I G F mul q bound labels E root w chain codes order b f).mpr hSelF
  obtain ⟨g,zg,beta,nbeta,hg,hfg,hzg,_,hbeta,hnbeta,hRankEq⟩ :=
    ForcingCohenRankConsumers.rank_decide hM hChoice env rho G F mul I w R id
      hw hMu hI hSmall hMergers hRow hm hp hG hF hr hRootA hRootH hTop hOrder hRanks hSelection hFamily hIncl
      hf hzf hb hnb hRb hntheta hForce
  obtain ⟨table,hBij,hIndices⟩ := ForcingOrdinalTable.indices_bijection hM hTable hElig
  obtain ⟨label,hlabel,hIndex⟩ := hBij.2 beta hbeta
  have hgP := (hp.2.2.1 g).mpr hg
  exact ⟨g,label,hg,(fun x hx => hfg x (hef x (hde x hx))),
    hlabel,hHS,theta,b,nb,ntheta,beta,nbeta,hElig,hb,hnb,(hIndices label beta).mpr hIndex,hntheta,hnbeta,
    ForcingCodeSelection.isSelected_mono hfg hSelF,
    ForcingPrincipalFilter.eqF_mono hM env rho mul hm hp hgP hr hfg hEq,⟨zg,hzg,hRankEq⟩,
    ForcingCodeLinks.links_mono hM env rho mul hm hp hgP (fun x hx => hfg x (hef x hx)) hLinksE⟩



end PPAC.Migration.ForcingGermDensity
