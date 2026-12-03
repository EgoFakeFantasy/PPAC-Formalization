/- Pinned ConcreteQuotients.code_ordinalType_cardinal and the OrdinalCount
consumer in GermSelectors. Reuse both actual counts and native Hartogs arithmetic. -/
import PPAC.Migration.ForcingProbeRows
import PPAC.Migration.ForcingCodeCardinals

namespace PPAC.Migration.ForcingConcreteOrdinalCount
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCofinal (Chain)
open ConstructionComponentCarrier (Code)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The source final contradiction: a Hartogs successor cannot fit in a
product of two sets bounded by its predecessor. All injections are internal. -/
theorem lower_bound (hM : FirstOrder.Theory.Models M nativeZF)
    {w Power continuum mu A theta Power' nu W : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hPower : (Project.FirstOrderSemantics.reduct M).IsPowerSetOf Power w)
    (hContinuum : (Project.FirstOrderSemantics.reduct M).IsCardinalOf (KuratowskiZF.interpretation hM) continuum Power)
    (hInfinite : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w continuum)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) mu continuum)
    (hA : (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) A mu)
    (hTheta : (Project.FirstOrderSemantics.reduct M).IsOrdinal theta)
    (hPower' : (Project.FirstOrderSemantics.reduct M).IsPowerSetOf Power' w)
    (hNu : (Project.FirstOrderSemantics.reduct M).IsCardinalOf (KuratowskiZF.interpretation hM) nu Power')
    (hW : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) W theta nu)
    (hCount : (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) A W) :
    (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) mu theta := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hKP := ZF.modelsKP hZF
  let pair := KuratowskiZF.interpretation hM
  have hPowerEq := hZF.1.eq_of_same_members Power' Power (fun x => (hPower' x).trans (hPower x).symm)
  subst Power'
  have hNuEq := hNu.eq hZF pair hContinuum
  subst nu
  rcases Structure.IsOrdinal.trichotomy hZF.1 hMu.1 hTheta
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP mu theta) with he | hmt | htm
  · have heq := hZF.1.eq_of_same_members mu theta he
    subst theta
    obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF pair mu
    exact ⟨id,hId.1⟩
  · exact ZF.exists_inclusionInjection hZF pair (hTheta.transitive.memberSubset hmt)
  · have hSmall := (hMu.2 theta hTheta).mp htm
    obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF pair continuum
    obtain ⟨p,hp⟩ := ExistingCardinalBounds.infinite_product_l pair hZF hw hInfinite hSmall ⟨id,hId.1⟩ hW
    obtain ⟨a,ha⟩ := hA.symm hZF pair
    obtain ⟨b,hb⟩ := hCount
    obtain ⟨ab,hab⟩ := ZF.exists_compositionInjection hZF pair ha.1 hb
    exact False.elim (hMu.not_cardinalLessOrEqual hKP (ZF.exists_compositionInjection hZF pair hab hp))

theorem count_with_family (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {k : Nat}
    (env : Fin k → M.Carrier .set)
    (rho : Fin 7 → Fin k)
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq r a U p e b t Ap Hp XP ordinal enum list J delta zero root vertices chain names Ar Hr codes order ranks selection group A P Power continuum coordS localS labelSet : Fin k)
    (targets copies multipliers : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmall : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hAq : ForcingSupportedNames.Range (env (rho 0)) (env q) (env Aq))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env Aq) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hrI : Injection (env (rho 0)) (env I) (env r))
    (hpI : Injection (env (rho 0)) (env I) (env p))
    (hAp : ForcingSupportedNames.Range (env (rho 0)) (env p) (env Ap))
    (hHp : ForcingLabelPermutations.Fixing (env G) (env Ap) (env Hp))
    (hXP : ForcingLocalNames.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env Hp) (env XP))
    (ha : (Project.FirstOrderSemantics.reduct M).mem (env a) (env (rho 0)))
    (he : (Project.FirstOrderSemantics.reduct M).mem (env e) (env (rho 0)))
    (hb : (Project.FirstOrderSemantics.reduct M).mem (env b) (env (rho 0)))
    (hae : ForcingDiagramOrder.Product (env mul) (env a) (env e) (env t))
    (hSuba : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env r) (env a) (env q))
    (hSubp : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env r) (env t) (env p))
    (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) (env enum) (env ordinal) (env XP))
    (hList : ForcingCollectedName.Collected ForcingPowerName.trueTest Fin.elim0 (env ordinal) (env enum) (env (rho 6)) (env list))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hzero : ForcingWithTopCarrier.Empty (env zero))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hRoot : Code (env root) (env r) (env a) (env U))
    (hAr : ForcingSupportedNames.Range (env (rho 0)) (env r) (env Ar))
    (hHr : ForcingLabelPermutations.Fixing (env G) (env Ar) (env Hr))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) (env order) (env codes))
    (hRanks : ForcingOrdinalRanks.Ranks
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env order) (env (rho 6)) (env ranks))
    (hSelection : ForcingCollectedName.Collected
      (ForcingCohenSelection.liftRelation (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id (rho 0) I (rho 2) w)
      env (env codes) (env ranks) (env (rho 6)) (env selection))
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun j => env (rho j)) (env G) (env F) (env group) (env codes) (env ranks))
    (hIncl : ForcingPowerName.Subset (env Hr) (env group))
    (hTwo : ∃ o, (Project.FirstOrderSemantics.reduct M).IsOrdinalOne o ∧ (Project.FirstOrderSemantics.reduct M).SuccessorOf (env B) o)
    (hP : ForcingCohenCoordinates.Cartesian (env A) (env A) (env P))
    (hA : ¬ ForcingSupportSize.Small (env A) (env w))
    (hCopies : ForcingOutsideCopies.Family (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env w) (env bound) (env labels) (env E) (env J) (env delta) (env list) (env P) targets copies)
    (hTargets : ForcingOutsideCopies.Targets (env (rho 0)) (env I) (env mul) (env r) (env b) (env p) (env P) multipliers targets)
    (hMultipliers : MapsTo (env P) (env (rho 0)) multipliers)
    (hProducts : ∀ i m, PureKuratowski.PairMember M i m multipliers → ForcingDiagramOrder.Product (env mul) m (env b) (env t))
    (hGeometry : ∀ i m, PureKuratowski.PairMember M i m multipliers → ForcingClassProfile.Geometry (env (rho 0)) (env mul) (env a) m (env t) (env U))
    (hIndependent : ∀ i j m n, PureKuratowski.PairMember M i m multipliers → PureKuratowski.PairMember M j n multipliers →
      i ≠ j → ConstructionDiagramPlacements.ConeEquality (env (rho 0)) (env mul) m n (env t))
    (hRangeJ : ForcingSupportedNames.Range (env (rho 0)) (env p) (env J))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hmark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hEHS : ForcingHS.HS ForcingProductFamily.actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hCoord : ForcingCohenCoordinates.Cartesian (env (rho 0)) (env K) (env coordS))
    (hLocal : ForcingCohenCoordinates.Cartesian (env coordS) (env B) (env localS))
    (hK : (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) (env K) (env mu))
    (hParameters : ConstructionConcreteCardinals.Parameters hM (env w) (env Power) (env continuum) (env mu))
    (hIndexCard : (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) (env A) (env mu))
    (hLabelCard : (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) (env labelSet) (env mu)) :
    ForcingGermDensity.OrdinalCount hM env rho mul w top selection r labelSet (env delta) := by
  intro f hf hdf theta ntheta htheta hntheta hEq
  obtain ⟨_,Power',nu,W,_,hPower',hNu,hW,hLower⟩ := ForcingProbeRows.count_with_family hM hChoice env rho
    w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq r a U p e b t Ap Hp XP ordinal enum list J delta zero root vertices chain names Ar Hr codes order ranks selection group A P targets copies multipliers
    theta ntheta f
    hw hMu hI hSmall hMergers hRow hm hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hrI hpI
    hAp hHp hXP ha he hb hae hSuba hSubp hEnum hList hJ hzero hNames hChain hRoot hAr hHr ((hp.2.2.1 f).mpr hf)
    hCarrier hOrder hRanks hSelection hFamily hIncl hntheta hEq hTwo hP hA hCopies hTargets hMultipliers hProducts hGeometry hIndependent hRangeJ hdf
  obtain ⟨hPower,hContinuum,hInfinite,_,hHartogs,_,_,hMuPow,_⟩ := hParameters
  have hMuTheta := lower_bound hM hw hPower hContinuum hInfinite hHartogs hIndexCard
    (ForcingGermDensity.ordinal_native htheta) hPower' hNu hW hLower
  obtain ⟨z,hz,hForce⟩ := hEq
  have hUpper := ForcingCodeCardinals.cardinal_le_at hM hChoice (ConstructionDirectedCardinality.models_zfc hM hChoice) env rho
    w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names r a U coordS localS codes order Ar Hr group ranks selection
    f z theta ntheta
    hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE
    hVertices hChain hf hRoot hCard hmark hEHS hCoord hLocal hCarrier hAr hHr hIncl hFamily hSelection hz hntheta hForce
    hOrder hRanks.1 hMuPow hK hTwo
  exact hLabelCard.trans (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM)
    (ZF.equinumerous_of_cardinalLessOrEqual (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) hMuTheta hUpper)

end PPAC.Migration.ForcingConcreteOrdinalCount
