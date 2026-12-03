/- Pinned AvailableRecords.le_of_common_and_range:196, intersection_le_root:208,
and eligibleSystem.intersection:281-289. Consume the existing actual quotient
intersection and eligibility reflection; return a member of the actual root Obj
with BOTH restricted Obj edges, not merely a class in the ambient quotient. -/
import PPAC.Migration.ForcingEligibleRestriction

namespace PPAC.Migration.ForcingEligibleIntersection
ppac_model M in_universe u
open ForcingSupportSize (Injection Small MapsTo)
open ForcingLocalQuotient (Classes Projection EqualityLaw)
open ForcingLocalRestriction (Restriction)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingSupportedNames (Range Supported)
set_option maxRecDepth 8192


theorem le_of_common_and_range (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e t r s : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (ht : Injection D I t) (hr : Injection D I r) (hs : Injection D I s)
    (htr : ForcingDiagramOrder.Le D mul t r) (hts : ForcingDiagramOrder.Le D mul t s)
    (hrs : ∀ z, ConstructionPlacementTriple.ImageAt s D z → ConstructionPlacementTriple.ImageAt r D z) :
    ForcingDiagramOrder.Le D mul r s := by
  obtain ⟨a,ha,hR⟩ := htr
  obtain ⟨b,hb,hS⟩ := hts
  obtain ⟨z,hbz,_⟩ := ht.1.1.2 b hb
  have hse := (hS e z).mpr ⟨hm.1.1,b,hb,((hm.1.2 b hb b).2).mpr rfl,hbz⟩
  obtain ⟨c,hc,hcz⟩ := hrs z ⟨e,hm.1.1,hse⟩
  obtain ⟨_,ac,_,hac,hacz⟩ := (hR c z).mp hcz
  have heq := ht.2 ac b z hacz hbz
  have hab : ForcingDiagramOrder.Product mul a c b := heq ▸ hac
  obtain ⟨u,hu,hU⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 c hc) hr
  have hTS := ForcingDiagramPoset.sub_sub hm ha hc hab hR hU
  have hus : u = s := ForcingDiagramPoset.injection_ext hM hu hs
    (fun x y => (hTS x y).trans (hS x y).symm)
  exact ⟨c,hc,hus ▸ hU⟩

theorem intersection_le_root (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e p s0 s1 q : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hs0 : Injection D I s0) (hp : Injection D I p) (hq : Injection D I q)
    (hs0p : ForcingDiagramOrder.Le D mul s0 p)
    (h0q : ForcingDiagramOrder.Le D mul s0 q) (h1q : ForcingDiagramOrder.Le D mul s1 q)
    (hInter : ConstructionDiagramPlacements.RangeIntersection D s0 s1 p) :
    ForcingDiagramOrder.Le D mul p q :=
  le_of_common_and_range hM hm hs0 hp hq hs0p h0q
    (fun z hz => (hInter z).mp ⟨ConstructionDescentPlacement.range_antitone h0q hz,
      ConstructionDescentPlacement.range_antitone h1q hz⟩)

theorem intersection (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s0 s1 v
      A0 A1 Ap fixing0 fixing1 fixingP c t b labels nameBound g
      X0 X1 XP XV Q0 Q1 QP pr0 pr1 prP prv f0 f1 k0 k1 x0 x1 y q Aq fixingQ E O0 O1 OP a0 a1 b0 b1 : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
    (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hFilter : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hp : Injection (env (rho 0)) I p) (hs0 : Injection (env (rho 0)) I s0)
    (hs1 : Injection (env (rho 0)) I s1) (hv : Injection (env (rho 0)) I v)
    (hs0p : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s0 p)
    (hs1p : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s1 p)
    (hInter : ConstructionDiagramPlacements.RangeIntersection (env (rho 0)) s0 s1 p)
    (hv0 : ForcingDiagramOrder.Le (env (rho 0)) (env mul) v s0)
    (hv1 : ForcingDiagramOrder.Le (env (rho 0)) (env mul) v s1)
    (hRange0 : Range (env (rho 0)) s0 A0) (hRange1 : Range (env (rho 0)) s1 A1)
    (hRangeP : Range (env (rho 0)) p Ap)
    (hFix0 : ForcingLabelPermutations.Fixing (env G) A0 fixing0)
    (hFix1 : ForcingLabelPermutations.Fixing (env G) A1 fixing1)
    (hFixP : ForcingLabelPermutations.Fixing (env G) Ap fixingP)

    (hc : ForcingConditionGraphs.FunctionOn K c) (ht : ForcingWithTopCarrier.Empty t)
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) I K c t b labels)
    (hBound : ForcingLabelBound.LabelBound (env (rho 6)) I K c t b nameBound)
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hX0 : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) nameBound fixing0 X0)
    (hX1 : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) nameBound fixing1 X1)
    (hXP : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) nameBound fixingP XP)
    (hpr0 : MapsTo X0 Q0 pr0) (hpr1 : MapsTo X1 Q1 pr1)
    (hQP : Classes (orderFormula (rho 0) mul) env (env (rho 6)) g p XP QP)
    (hPr0 : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g s0 X0 pr0)
    (hPr1 : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g s1 X1 pr1)
    (hPrP : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g p XP prP)
    (hPrv : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g v XV prv)
    (hF0 : Restriction pr0 prv f0) (hF1 : Restriction pr1 prv f1)
    (hK0 : Restriction prP pr0 k0) (hK1 : Restriction prP pr1 k1)
    (hq : Injection (env (rho 0)) I q)
    (hRangeQ : Range (env (rho 0)) q Aq)
    (hFixQ : ForcingLabelPermutations.Fixing (env G) Aq fixingQ)
    (hE : Supported (fun i => env (rho i)) fixingQ E)
    (hO0 : ForcingEligibleObjects.Carrier (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (env (rho 0)) (env mul) (env (rho 6)) g s0 q labels E pr0 Q0 O0)
    (hO1 : ForcingEligibleObjects.Carrier (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (env (rho 0)) (env mul) (env (rho 6)) g s1 q labels E pr1 Q1 O1)
    (hOP : ForcingEligibleObjects.Carrier (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (env (rho 0)) (env mul) (env (rho 6)) g p q labels E prP QP OP)
    (hA0 : ForcingEligibleRestriction.Restricts a0 f0 O0) (hA1 : ForcingEligibleRestriction.Restricts a1 f1 O1)
    (hB0 : ForcingEligibleRestriction.Restricts b0 k0 OP) (hB1 : ForcingEligibleRestriction.Restricts b1 k1 OP)
    (hE0 : PureKuratowski.PairMember M x0 y a0) (hE1 : PureKuratowski.PairMember M x1 y a1) :
    ∃ x, (Project.FirstOrderSemantics.reduct M).mem x OP ∧
      PureKuratowski.PairMember M x x0 b0 ∧ PureKuratowski.PairMember M x x1 b1 := by
  obtain ⟨he0,hx0⟩ := (hA0 x0 y).mp hE0
  obtain ⟨he1,hx1⟩ := (hA1 x1 y).mp hE1
  obtain ⟨_,h0q,hel0⟩ := (hO0 x0).mp hx0
  obtain ⟨_,h1q,_⟩ := (hO1 x1).mp hx1
  have hpq := intersection_le_root hM hm hs0 hp hq hs0p h0q h1q hInter
  obtain ⟨x,hx,hk0,hk1⟩ := ForcingLocalIntersection.intersection hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs0 hs1 hv hs0p hs1p hInter hv0 hv1
    hRange0 hRange1 hRangeP hFix0 hFix1 hFixP hc ht hLabels hBound hg hX0 hX1 hXP
    hpr0 hpr1 hQP hPr0 hPr1 hPrP hPrv hF0 hF1 hK0 hK1 he0 he1
  have hAqP : ForcingPowerName.Subset Aq Ap := fun z hz =>
    (hRangeP z).mpr (ConstructionDescentPlacement.range_antitone hpq ((hRangeQ z).mp hz))
  have hEP := ForcingSupportedNames.supported_mono hFixQ hFixP hAqP hE
  have hel := (ForcingEligibilityReflection.eligible_restrict_iff hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs0 hs0p hRangeP hFixP hg
    hc ht hLabels hEP hXP hPrP hPr0 hK0 hk0).mp hel0
  have hxO := (hOP x).mpr ⟨hx,hpq,hel⟩
  exact ⟨x,hxO,(hB0 x x0).mpr ⟨hk0,hxO⟩,(hB1 x x1).mpr ⟨hk1,hxO⟩⟩


end PPAC.Migration.ForcingEligibleIntersection
