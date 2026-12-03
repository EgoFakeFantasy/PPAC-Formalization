/- Pinned AvailableRecords.eligible_restrict_iff:77-97.
Apply the existing root theorem to the exact isClass formula. LabelSet fixation
is derived from its concrete constructor, not imposed as a new premise. -/
import PPAC.Migration.ForcingEligibility

namespace PPAC.Migration.ForcingEligibilityReflection
ppac_model M in_universe u
open Source.SetLanguage (args1 args2 args3)
open ForcingEligibility (EligibleName Eligible isClass)
open ForcingSupportSize (Injection Small MapsTo)
open ForcingLocalQuotient (Projection EqualityLaw)
open ForcingLocalRestriction (Restriction)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingSupportedNames (Range Supported)
open ForcingSupportingRoot (Code code_mem exists_code code_le restricted_condition)
set_option maxRecDepth 8192

model_theorem eligibleName_reflect ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s g A fixing labels E sigma : M.Carrier .set}
    ⟪activeDiagramSystem⟫ (hs : Injection (env (rho 0)) I s)
    (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hRange : Range (env (rho 0)) p A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)

    (hSigma : Supported (fun i => env (rho i)) fixing sigma)
    (hLabels : Supported (fun i => env (rho i)) fixing labels)
    (hE : Supported (fun i => env (rho i)) fixing E)
    (he : EligibleName (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
      env (env (rho 6)) g s labels E sigma) :
    EligibleName (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
      env (env (rho 6)) g p labels E sigma := by
  obtain ⟨d,z,hdg,hz,hforce⟩ := he
  have hd := (hpres.2.2.1 d).mp (hg.1 d hdg)
  obtain ⟨dR,hdR,hR,_⟩ := ConstructionCohenCompatibility.exists_restrict hM hd A
  obtain ⟨zR,hzR⟩ := exists_code hM dR p
  have hdRg := hg.2.2.1 d dR hdg ((hpres.2.2.1 dR).mpr hdR)
    (fun t ht => ((hR t).mp ht).1)
  have hsup : ∀ i : Fin 3, Supported (fun j => env (rho j)) fixing (args3 sigma labels E i) := by
    intro i
    exact Fin.cases hSigma (fun i => Fin.cases hLabels (fun i => Fin.cases hE (fun i => Fin.elim0 i) i) i) i
  exact ⟨dR,zR,hdRg,hzR,ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs hsp hd hRange hFix hR hz hzR
    (isClass 0 1 2) (args3 sigma labels E) hsup hforce⟩

model_theorem eligible_restrict_iff ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s g A fixing c t b labels E nameBound X Y pr ps f x y : M.Carrier .set}
    ⟪activeDiagramSystem⟫ (hs : Injection (env (rho 0)) I s)
    (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hRange : Range (env (rho 0)) p A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)

    (hc : ForcingConditionGraphs.FunctionOn K c) (ht : ForcingWithTopCarrier.Empty t)
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) I K c t b labels)
    (hE : Supported (fun i => env (rho i)) fixing E)
    (hX : ForcingLocalNames.Carrier (fun i => env (rho i)) (env G) (env F) nameBound fixing X)
    (hPr : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g p X pr)
    (hPs : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g s Y ps)
    (hRestr : Restriction pr ps f) (hxy : PureKuratowski.PairMember M x y f) :
    Eligible (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (env (rho 6)) g s labels E ps y ↔
      Eligible (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env (env (rho 6)) g p labels E pr x := by
  constructor
  · intro hy
    obtain ⟨sigma,hsx,hsy⟩ := (hRestr x y).mp hxy
    have hn := (ForcingEligibility.eligible_ofName hM env rho G F mul hm hpres hg hs hPs hsy).mp hy
    have hSigma := ((hX sigma).mp ((hPr sigma x).mp hsx).1).2
    have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
    have hFixed := (ForcingLabelSet.HS_and_fixed hM (fun i => env (rho i)) hpres hG hNormal hFilter hw
      ((ForcingSupportSize.native_small hM w mu).mpr hMu.2) hc ht hLabels).2
    have hLabelsFixed : Supported (fun i => env (rho i)) fixing labels :=
      fun pi hpi a ha => hFixed pi ((hFix pi).mp hpi).1 a ha
    exact ⟨sigma,hsx,eligibleName_reflect hM hChoice env rho G F mul
      hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs hsp hRange hFix hg hSigma hLabelsFixed hE hn⟩
  · exact ForcingEligibility.eligible_restrict hM env rho G F mul hm hpres hg hp hs hsp hPr hRestr hxy


end PPAC.Migration.ForcingEligibilityReflection
