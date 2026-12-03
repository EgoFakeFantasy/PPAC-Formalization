/- Pinned LocalQuotient.restrict_injective:511-532. Reflect EqG to the
original supporting root using the existing Cohen restriction and root theorem. -/
import PPAC.Migration.ForcingLocalRestriction

namespace PPAC.Migration.ForcingLocalInjectivity
ppac_model M in_universe u
open Source.SetLanguage (args2)
open ForcingSupportSize (Injection Small MapsTo)
open ForcingLocalAtomic (EqG)
open ForcingLocalQuotient (Projection EqualityLaw)
open ForcingLocalRestriction (Restriction)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
open ForcingSupportedNames (Range Supported)
open ForcingSupportingRoot (Code code_mem exists_code code_le restricted_condition)
set_option maxRecDepth 8192

theorem eqG_reflect (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s g A fixing sigma tau : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
    (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hFilter : ForcingSupportFilter.Filter I (env G) mu (env F))

    (hp : Injection (env (rho 0)) I p) (hs : Injection (env (rho 0)) I s)
    (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hRange : Range (env (rho 0)) p A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hSigma : Supported (fun i => env (rho i)) fixing sigma)
    (hTau : Supported (fun i => env (rho i)) fixing tau)
    (he : EqG (orderFormula (rho 0) mul) env (env (rho 6)) g s sigma tau) :
    EqG (orderFormula (rho 0) mul) env (env (rho 6)) g p sigma tau := by
  obtain ⟨d,z,hdg,hz,heq⟩ := he
  have hd := (hpres.2.2.1 d).mp (hg.1 d hdg)
  obtain ⟨dR,hdR,hR,_⟩ := ConstructionCohenCompatibility.exists_restrict hM hd A
  obtain ⟨zR,hzR⟩ := exists_code hM dR p
  have hdRg := hg.2.2.1 d dR hdg ((hpres.2.2.1 dR).mpr hdR)
    (fun t ht => ((hR t).mp ht).1)
  have hsup : ∀ j : Fin 2, Supported (fun i => env (rho i)) fixing (args2 sigma tau j) := by
    intro j
    exact Fin.cases hSigma (fun j => Fin.cases hTau (fun j => Fin.elim0 j) j) j
  have heR : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma tau zR :=
    ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul
      hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs hsp hd hRange hFix hR hz hzR
      (.equal (0 : Fin 2) 1) (args2 sigma tau) hsup heq
  exact ⟨dR,zR,hdRg,hzR,heR⟩

theorem restrict_injective (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s g A fixing nameBound X Y Q T pr ps f : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
    (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hFilter : ForcingSupportFilter.Filter I (env G) mu (env F))

    (hp : Injection (env (rho 0)) I p) (hs : Injection (env (rho 0)) I s)
    (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hRange : Range (env (rho 0)) p A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hX : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) nameBound fixing X)
    (hPr : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g p X pr)
    (hPs : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g s Y ps)
    (hf : MapsTo Q T f) (hRestr : Restriction pr ps f) : Injection Q T f := by
  refine ⟨hf,?_⟩
  intro x y z hx hy
  obtain ⟨sigma,hsc,hsz⟩ := (hRestr x z).mp hx
  obtain ⟨tau,htc,htz⟩ := (hRestr y z).mp hy
  have hnSigma := (hX sigma).mp ((hPr sigma x).mp hsc).1
  have hnTau := (hX tau).mp ((hPr tau y).mp htc).1
  have he := (ForcingLocalQuotient.equality_law hM env rho mul hm hpres hg hs hPs
    sigma tau z z hsz htz).mp rfl
  have heR := eqG_reflect hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm
    hpres hG hFilter hp hs hsp hRange hFix hg hnSigma.2 hnTau.2 he
  exact (ForcingLocalQuotient.equality_law hM env rho mul hm hpres hg hp hPr
    sigma tau x y hsc htc).mpr heR


end PPAC.Migration.ForcingLocalInjectivity
