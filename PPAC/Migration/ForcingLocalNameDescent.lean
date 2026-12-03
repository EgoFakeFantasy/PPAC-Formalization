/- Pinned LocalQuotients.localName_descent:374-395.
Consume the completed support_descent, normalize its actual witness into the
ground carrier, and preserve both original restricted forcing equalities. -/
import PPAC.Migration.ForcingSupportDescent
import PPAC.Migration.ForcingLocalNormalize

namespace PPAC.Migration.ForcingLocalNameDescent
ppac_model M in_universe u
open ForcingSupportSize (Injection Small)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
open ForcingSupportedNames (Range Supported)
open ForcingSupportingRoot (Code code_mem exists_code code_le restricted_condition)
open ConstructionCohenCompatibility (Restricted)
set_option maxRecDepth 8192

model_theorem localName_descent ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p s0 s1 v
      A0 A1 Ap fixing0 fixing1 fixingP d d0 d1 z z0 z1 sigma0 sigma1 c t b labels nameBound : M.Carrier .set}
    ⟪activeDiagramSystem⟫ ⟪intersectionPlacement⟫
    (hn0 : ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) nameBound fixing0 sigma0)
    (hn1 : ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) nameBound fixing1 sigma1)
    (hd : ForcingCohenConditions.Condition (env (rho 2)) w d)
    (hRestr0 : Restricted A0 d d0) (hRestr1 : Restricted A1 d d1)
    (hz : Code z d v) (hz0 : Code z0 d0 s0) (hz1 : Code z1 d1 s1)
    (heq : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma0 sigma1 z)
    (hc : ForcingConditionGraphs.FunctionOn K c) (ht : ForcingWithTopCarrier.Empty t)
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) I K c t b labels)
    (hBound : ForcingLabelBound.LabelBound (env (rho 6)) I K c t b nameBound) :
    ∃ sigma, ForcingLocalNames.LocalName (fun i => env (rho i)) (env G) (env F) nameBound fixingP sigma ∧
      Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma sigma0 z0 ∧
      Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma sigma1 z1 := by
  obtain ⟨nu,hnu,hfixed,he0,he1⟩ := ForcingSupportDescent.support_descent hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hFilter hp hs0 hs1 hv hs0p hs1p hInter hv0 hv1
    hRange0 hRange1 hRangeP hFix0 hFix1 hFixP hn0.1.1 hn1.1.1 hn0.2 hn1.2
    hd hRestr0 hRestr1 hz hz0 hz1 heq
  have hApI : ForcingPowerName.Subset Ap I := by
    intro j hj
    obtain ⟨i,_,hij⟩ := (hRangeP j).mp hj
    exact hp.1.2 i j hij
  obtain ⟨name,hn,hnEq⟩ := ForcingLocalNormalize.normalize_at_values hM env rho G F mul hw hMu hm hpres
    hG hFilter hc ht hLabels hBound hApI hFixP hnu hfixed
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have htW := (hpres.2.2.2.2.2 t).mpr (Or.inl ht)
  have hTop (q : M.Carrier .set) (_hq : (Project.FirstOrderSemantics.reduct M).mem q (env (rho 6))) :
      ForcingMapConditions.MapRel (orderFormula (rho 0) mul) env q t :=
    (orderFormula_semantics env (rho 0) mul q t).mpr (Or.inl ht)
  have finish (p tau : M.Carrier .set)
      (hpW : (Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)))
      (hb : ForcingPowerName.Subset tau nameBound)
      (he : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) nu tau p) :
      Forces true (orderFormula (rho 0) mul) env (env (rho 6)) name tau p := by
    have hsub := ForcingLabelBound.normalized_subset hM (orderFormula (rho 0) mul)
      (ForcingPairUnion.domain rho G F) env hLabels hBound hb htW hTop (p := p)
    have hNuSub := (ForcingPowerName.subset_congr hM hpre he
      (ForcingAtomicBasic.eq_refl hM hpre labels p hpW)).mpr hsub
    exact ForcingAtomicLaws.eq_trans hM hpre
      (ForcingAtomicBasic.eq_symm hM (hnEq p hpW hNuSub)) he
  exact ⟨name,hn,
    finish z0 sigma0 (code_mem hpres (restricted_condition hM hd hRestr0) hs0 hz0) hn0.1.2 he0,
    finish z1 sigma1 (code_mem hpres (restricted_condition hM hd hRestr1) hs1 hz1) hn1.1.2 he1⟩

end PPAC.Migration.ForcingLocalNameDescent
