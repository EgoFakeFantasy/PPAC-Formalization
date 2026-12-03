/- Pinned AvailableRecords.eligibleSystem:275-279. Discharge quotient-law
premises using the actual LocalQuotient producers. No identity, composition
or injection law is assumed as an input; carriers, projections and the exact
constructed restriction graphs remain explicit for indexed assembly. -/
import PPAC.Migration.ForcingEligibleIntersection

namespace PPAC.Migration.ForcingEligibleLaws
ppac_model M in_universe u
open ForcingSupportSize (Injection Small MapsTo)
open ForcingLocalQuotient (Projection EqualityLaw)
open ForcingLocalRestriction (Restriction)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingSupportedNames (Range Supported)
set_option maxRecDepth 8192

theorem restrict_injective (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s g A fixing nameBound X Y Q T pr ps f V J a : M.Carrier .set}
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
    (hf : MapsTo Q T f) (hRestr : Restriction pr ps f)
    (hA : ForcingEligibleRestriction.Restricts a f V) (hMap : MapsTo V J a) : Injection V J a := by
  exact ForcingEligibleRestriction.restrict_injective
    (ForcingLocalInjectivity.restrict_injective hM hChoice env rho G F mul
      hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs hsp hRange hFix hg hX hPr hPs hf hRestr)
    hA hMap


end PPAC.Migration.ForcingEligibleLaws
