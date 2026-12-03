/- Pinned ClassFibers.outsideClassSet / outsideClassSet_denseBelow:255-306.
Consumer: ConcreteQuotients.nonwellorderable_quotient_bijection:401-443.
Keep the actual canonical quotient class, condition support coverage,
nontrivial right factor, and persistent exclusion from the ENTIRE local list.
Reuse the existing ideal-free outside-list theorem, support and diagram APIs. -/
import PPAC.Migration.ForcingUniformInverseGraph
import PPAC.Migration.ForcingAssignedGraphOnto

namespace PPAC.Migration.ForcingOutsideClassSet
ppac_model M in_universe u
open ForcingMapConditions (MapRel)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingProductFamily (actionFormula)
open ForcingSupportSize (Small Injection)
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

def Witness {k : Nat} (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K G F mul one q labelMap top bit labels E bound list : Fin k) (a : M.Carrier .set) : Prop :=
  ∃ t b At Ht z j cls,
    Injection (env (rho 0)) (env I) t ∧
    (Project.FirstOrderSemantics.reduct M).mem b (env (rho 0)) ∧ b ≠ env one ∧
    ForcingDiagramOrder.Sub (env (rho 0)) (env mul) t b (env q) ∧
    ForcingSupportedNames.Range (env (rho 0)) t At ∧
    ForcingLabelPermutations.Fixing (env G) At Ht ∧
    ConstructionCohenCompatibility.Within a At ∧ ForcingSupportingRoot.Code z a t ∧
    (Project.FirstOrderSemantics.reduct M).mem j At ∧
    MapRel (ForcingRelationClassMove.family rho G F mul I K labelMap top bit labels E) env j cls ∧
    ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) (env bound) Ht cls ∧
    ForcingOutsideLocal.Outside (orderFormula (rho 0) mul) env (env (rho 6)) z cls (env list)

theorem denseBelow (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I K B w G F mul one mu mark q A Hq labelMap top bit labels E bound names alpha enum list nalpha Y d0 z0 : Fin k)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w)
      (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hRange : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hFix : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun i => env (rho i)) (env Hq) (env E))
    (hEHS : ForcingHS.HS actionFormula (fun i => env (rho i)) (env G) (env (rho 6)) (env F) (env E))
    (hNames : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) (env bound) (env Hq) (env names))
    (hAlpha : ForcingRawRank.Ordinal (env alpha))
    (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo
      (KuratowskiZF.interpretation hM) (env enum) (env alpha) (env names))
    (hList : ForcingCollectedName.Collected ForcingPowerName.trueTest Fin.elim0 (env alpha) (env enum) (env (rho 6)) (env list))
    (hChecked : ForcingCheckName.Checked (env top) (env alpha) (env nalpha))
    (hY : ForcingQuotientName.Quotient env rho G F mul I K labelMap top bit labels E (env Y))
    (hd0 : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d0))
    (hz0 : ForcingSupportingRoot.Code (env z0) (env d0) (env q))
    (hnot : ForcingFormula.Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (Source.SetLanguage.args1 (env Y)) (env (rho 6)) (env z0) (ForcingCheckOrdinal.wellorderable 0).neg) :
    ∀ d, ForcingCohenConditions.Condition (env (rho 2)) (env w) d → ForcingPowerName.Subset (env d0) d →
      ∃ a, ForcingCohenConditions.Condition (env (rho 2)) (env w) a ∧ ForcingPowerName.Subset d a ∧
        Witness env rho I K G F mul one q labelMap top bit labels E bound list a := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hSmallW : Small (env w) (env mu) := (ForcingSupportSize.native_small hM _ _).mpr hMu.2
  obtain ⟨dToMu,hdToMu⟩ := hCard.1
  have hSmallD : Small (env (rho 0)) (env mu) := (ForcingSupportSize.native_small hM _ _).mpr ⟨dToMu,hdToMu.1⟩
  have hLarge : ¬ Small (env I) (env mu) := by
    intro h
    exact hI.not_cardinalLessOrEqual (ZF.modelsKP hZF) ((ForcingSupportSize.native_small hM _ _).mp h)
  obtain ⟨Ar,hAr,hArI,hArSmall⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hq hSmallD
  have hArA := ForcingCohenOrderAction.image_unique hM hAr hRange
  subst Ar
  have hHq := ForcingConjugationGraph.fixing_subgroup hM hG hFix hArI
  have hHqF := (hF (env Hq)).mpr ⟨hHq,env A,env Hq,hArI,hArSmall,hFix,fun _ h => h⟩
  obtain ⟨hYHS,hYFixed⟩ := ForcingQuotientName.hs_and_fixed hM env rho G F mul I K labelMap top bit labels E
    hp hG hF hw hMu hLabelMap hTop hLabels hEHS hY
  have hYSupport : ForcingSupportedNames.Supported (fun i => env (rho i)) (env Hq) (env Y) :=
    fun pi hpi a ha => hYFixed pi ((hFix pi).mp hpi).1 a ha (hE pi hpi a ha)
  have hz0W := ForcingSupportingRoot.code_mem hp hd0 hq hz0
  intro d hd hdd0
  obtain ⟨zp,hzp⟩ := ForcingSupportingRoot.exists_code hM d (env q)
  have hzpW := ForcingSupportingRoot.code_mem hp hd hq hzp
  have hzpz0 := (orderFormula_semantics env (rho 0) mul zp (env z0)).mpr
    ((ForcingSupportingRoot.code_le hzp hz0).mpr ⟨hdd0,ForcingDiagramPoset.le_refl hm hq⟩)
  obtain ⟨s,hs,hsp,y,_,hy,hout⟩ := ForcingUniformInverseGraph.outside_localList hM env rho
    I K B w G F Hq mul top bound names alpha enum list nalpha Y (env z0)
    hp hG hNormal hHq hHqF hTop hpre hNames hAlpha hEnum hList hChecked hYHS hYSupport hz0W hnot zp hzpW hzpz0
  obtain ⟨u,j,cls,hu,hus,hFamily,hyc⟩ :=
    ((ForcingQuotientName.mem_quotient hM env rho G F mul I K labelMap top bit labels E hY hpre hs).mp hy)
      s hs (hpre.1 s hs)
  obtain ⟨hj,hclsHS,xj,hxj,hcls⟩ :=
    (ForcingRelationClassMove.family_semantics env rho G F mul I K labelMap top bit labels E j cls).mp hFamily
  obtain ⟨a,root,c,ha,hRoot,hc,hcu⟩ := ForcingLabelDensity.exists_condition_below hM hp hm hq hu
  have hcW := ForcingSupportingRoot.code_mem hp ha hRoot hc
  have hcu' := (orderFormula_semantics env (rho 0) mul c u).mpr hcu
  have hcp := hpre.2 c u zp hcW hu hzpW hcu' (hpre.2 u s zp hu hs hzpW hus hsp)
  have hBase := (ForcingSupportingRoot.code_le hc hzp).mp ((orderFormula_semantics env (rho 0) mul c zp).mp hcp)
  obtain ⟨support,hSupport,hSupportI,hSupportW⟩ := ConstructionCohenCompatibility.exists_support hM hw hp.1 hp.2.1 ha
  obtain ⟨sw,hsw⟩ := (ForcingSupportSize.native_small hM support (env w)).mp hSupportW
  obtain ⟨wm,hwm⟩ := hMu.2
  have hSupportMu := ZF.exists_compositionInjection hZF pair hsw hwm
  obtain ⟨single,hSingle⟩ := ForcingWithTopCarrier.exists_single hM j
  have hSingleMu := ForcingLabelNames.singleton_small hM hw hSmallW hSingle
  obtain ⟨cover,hUnion⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) support single
  have hCoverI : (Project.FirstOrderSemantics.reduct M).MemberSubset cover (env I) := by
    intro z hz
    rcases (hUnion z).mp hz with hz | hz
    · exact hSupportI z hz
    · exact ((hSingle z).mp hz).symm ▸ hj
  have hCoverMu : Small cover (env mu) := (ForcingSupportSize.native_small hM _ _).mpr
    (ExistingCardinalBounds.infinite_union_two_l pair hZF hw hMu hSupportMu
      ((ForcingSupportSize.native_small hM _ _).mp hSingleMu) hUnion)
  obtain ⟨t,ht,hSub,hCover⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard
    (hm.2.1 (env mark) hMark) hRoot hCoverI hCoverMu
  have htr : ForcingDiagramOrder.Le (env (rho 0)) (env mul) t root := ⟨env mark,hMark,hSub⟩
  obtain ⟨b,hb,hSubq⟩ := ForcingDiagramPoset.le_trans hm htr hBase.2
  obtain ⟨At,hAt,hAtI,_⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 ht hSmallD
  obtain ⟨Ht,hHt⟩ := ForcingLabelPermutations.exists_fixing hM (env G) At
  have hjT := (hAt j).mpr (hCover j ((hUnion j).mpr (Or.inr ((hSingle j).mpr rfl))))
  have hWithin : ConstructionCohenCompatibility.Within a At := by
    intro i k v he
    exact (hAt i).mpr (hCover i ((hUnion i).mpr (Or.inl ((hSupport i).mpr ⟨k,v,he⟩))))
  have hAAt : ForcingPowerName.Subset (env A) At := fun i hi =>
    (hAt i).mpr (ConstructionDescentPlacement.range_antitone ⟨b,hb,hSubq⟩ ((hRange i).mp hi))
  have hEt := ForcingSupportedNames.supported_mono hFix hHt hAAt hE
  let classEnv : Fin (k+1) → M.Carrier .set := Fin.cases xj env
  have heClass (i : Fin k) : classEnv i.succ = env i := rfl
  obtain ⟨tau,hLocal,htauClass',_⟩ := ForcingRelationClass.actual_labelClass hM classEnv
    (fun i => (rho i).succ) G.succ F.succ mul.succ labels.succ E.succ 0
    hw hMu hm hp hG hF hLabelMap hTop hLabels hxj hBound hAtI hHt hjT hEHS hEt
  have hRClass (v w : M.Carrier .set) :
      MapRel (orderFormula (rho 0).succ mul.succ) classEnv v w ↔ MapRel (orderFormula (rho 0) mul) env v w := by
    simp only [orderFormula_semantics,heClass]
  have hHClass (v : M.Carrier .set) :
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain (fun i => (rho i).succ) G.succ F.succ) classEnv v ↔
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env v := by
    simp only [ForcingPairUnion.domain_semantics,heClass]
  have htauClass : ForcingRelationClass.Class (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
      env (env (rho 6)) (env labels) (env E) xj tau := by
    intro child z
    exact (htauClass' child z).trans (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (ForcingEquivariantMix.forces_order_congr hRClass false (env (rho 6)) child (env labels) z)
        (ForcingSeparation.force_congr hRClass hHClass _ _ _ _))))
  have hclsEq := ForcingRelationClassMove.class_unique hM (ForcingHS.isName hclsHS)
    (ForcingHS.isName hLocal.1.1) hcls htauClass
  have hLocalCls : ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) (env bound) Ht cls := hclsEq.symm ▸ hLocal
  obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM a t
  have hzW := ForcingSupportingRoot.code_mem hp ha ht hz
  have hzc := (orderFormula_semantics env (rho 0) mul z c).mpr
    ((ForcingSupportingRoot.code_le hz hc).mpr ⟨fun _ h => h,htr⟩)
  have hzu := hpre.2 z c u hzW hcW hu hzc hcu'
  have hzs := hpre.2 z u s hzW hu hs hzu hus
  have hOutside : ForcingOutsideLocal.Outside (orderFormula (rho 0) mul) env (env (rho 6)) z cls (env list) := by
    intro v hv hvz hmemb
    have hvu := hpre.2 v z u hv hzW hu hvz hzu
    exact hout v hv (hpre.2 v z s hv hzW hs hvz hzs)
      ((ForcingAtomicLaws.mem_congr_left hM hpre (ForcingAtomicBasic.eq_mono hM hpre hv hvu hyc)).mpr hmemb)
  have hbn : b ≠ env one := by
    intro he
    have htq : t = env q := ForcingDiagramPoset.injection_ext hM ht hq
      (fun x y => ((ForcingDiagramPoset.sub_one hm ht) x y).trans ((he ▸ hSubq) x y).symm)
    have hRangeqT : ForcingSupportedNames.Range (env (rho 0)) (env q) At := htq ▸ hAt
    have hAtA := ForcingCohenOrderAction.image_unique hM hRangeqT hRange
    have hHtq : ForcingLabelPermutations.Fixing (env G) (env A) Ht := hAtA ▸ hHt
    have hHteq := ForcingLabelPermutations.fixing_unique hM hHtq hFix
    have hLocalQ : ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) (env bound) (env Hq) cls := hHteq ▸ hLocalCls
    exact hOutside z hzW (hpre.1 z hzW)
      (ForcingLocalList.localName_mem_localList hM (orderFormula (rho 0) mul) env (fun i => env (rho i))
        hpre hNames hEnum hList hzW hLocalQ)
  exact ⟨a,ha,hBase.1,t,b,At,Ht,z,j,cls,ht,hb,hbn,hSubq,hAt,hHt,hWithin,hz,hjT,hFamily,hLocalCls,hOutside⟩

end PPAC.Migration.ForcingOutsideClassSet
