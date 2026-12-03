/- Pinned OrdinalCodes.forces_at_root:260, eq_at_root:271 and
ordinal_decide_at_root:287. Reuse actual supporting-root reflection and
ordinary ordinal decision; the full Cohen condition and SAME root remain. -/
import PPAC.Migration.ForcingOrdinalCoding
import PPAC.Migration.ForcingSupportingRoot

namespace PPAC.Migration.ForcingOrdinalRoot
ppac_model M in_universe u
open Source (Formula)
open Source.SetLanguage (args2)
open ForcingSupportSize (Injection Small)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingMapConditions (MapRel)
open ForcingFormula (Force)
open ForcingAtomicRelations (Forces forces)
open ForcingCohenConditions (Condition)
open ForcingSupportedNames (Supported)
open ForcingSupportingRoot (Code code code_mem code_le exists_code)
open ForcingCheckName (Checked checkName)
open ForcingRawRank (Rank Ordinal)
set_option maxRecDepth 8192

theorem check_supported (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 7 → M.Carrier .set)
    {I K B w top x name fixing : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (ht : ForcingWithTopCarrier.Empty top) (hn : Checked top x name) : Supported v fixing name := by
  intro g _ act hact
  have ha := (mapRel_action v g act).mp hact
  have hr := (ForcingProductFamily.action_permutation ha).1
  have htP := (hp.2.2.2.2.2 top).mpr (Or.inl ht)
  obtain ⟨out,hout⟩ := ForcingNameConjugacy.exists_action hM hr name
  have he := ForcingCheckNameLaws.action_fixed hM (args2 (v 6) act) (0 : Fin 2) 1 hr
    (Or.inl ⟨htP,ForcingProductFamily.top_fixed hp ht ha⟩) hn hout
  exact he ▸ hout

def RootDecision {k : Nat} (L : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (P S w top sigma root d rank : M.Carrier .set) : Prop :=
  ∃ e z beta nb, Condition S w e ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset d e ∧
    Code z e root ∧ Ordinal beta ∧ (beta = rank ∨ (Project.FirstOrderSemantics.reduct M).mem beta rank) ∧
      Checked top beta nb ∧ Forces true L env P sigma nb z

section Root
variable (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B p A fixing : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
    (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hp : Injection (env (rho 0)) I p)
    (hRange : ForcingStabilizerTransport.Image p (env (rho 0)) A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
include hM hChoice hw hMu hI hD hMergers hRow hm hpres hG hF hp hRange hFix

theorem forces_at_root {n : Nat} {s d z zr : M.Carrier .set}
    (hs : Injection (env (rho 0)) I s) (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hd : Condition (env (rho 2)) w d) (hz : Code z d s) (hzr : Code zr d p)
    (phi : Formula n) (v : Fin n → M.Carrier .set)
    (hsup : ∀ j, Supported (fun i => env (rho i)) fixing (v j))
    (hforce : Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env v (env (rho 6)) z phi) :
    Force (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env v (env (rho 6)) zr phi := by
  obtain ⟨dR,hdR,hR,_⟩ := ConstructionCohenCompatibility.exists_restrict hM hd A
  obtain ⟨zR,hzR⟩ := exists_code hM dR p
  have h := ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm
    hpres hG hF hp hs hsp hd hRange hFix hR hz hzR phi v hsup hforce
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  exact ForcingFormula.mono hM hpre phi v (code_mem hpres hdR hp hzR) (code_mem hpres hd hp hzr)
    ((orderFormula_semantics env (rho 0) mul zr zR).mpr ((code_le hzr hzR).mpr
      ⟨fun t ht => ((hR t).mp ht).1,ForcingDiagramPoset.le_refl hm hp⟩)) h

theorem eq_at_root {s d z zr tau sigma : M.Carrier .set}
    (hs : Injection (env (rho 0)) I s) (hsp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s p)
    (hd : Condition (env (rho 2)) w d) (hz : Code z d s) (hzr : Code zr d p)
    (htau : Supported (fun i => env (rho i)) fixing tau)
    (hsigma : Supported (fun i => env (rho i)) fixing sigma)
    (he : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) tau sigma z) :
    Forces true (orderFormula (rho 0) mul) env (env (rho 6)) tau sigma zr := by
  have hsup : ∀ j : Fin 2, Supported (fun i => env (rho i)) fixing (args2 tau sigma j) := by
    intro j
    refine Fin.cases htau (fun i => ?_) j
    exact Fin.cases hsigma (fun v => Fin.elim0 v) i
  exact forces_at_root hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm hpres hG hF hp hRange hFix
    hs hsp hd hz hzr (.equal (0 : Fin 2) 1) (args2 tau sigma) hsup he

theorem ordinal_decide_at_root {d z top sigma rank : M.Carrier .set}
    (hd : Condition (env (rho 2)) w d) (hz : Code z d p) (ht : ForcingWithTopCarrier.Empty top)
    (hHS : ForcingHS.HS actionFormula (fun i => env (rho i)) (env G) (env (rho 6)) (env F) sigma)
    (hsup : Supported (fun i => env (rho i)) fixing sigma) (hrank : Rank sigma rank)
    (ho : ForcingOrdinalTransitivity.OrdF (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F)
      env (env (rho 6)) z sigma) :
    RootDecision (orderFormula (rho 0) mul) env (env (rho 6)) (env (rho 2)) w top sigma p d rank := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have htP := (hpres.2.2.2.2.2 top).mpr (Or.inl ht)
  have htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q (env (rho 6)) →
      MapRel (orderFormula (rho 0) mul) env q top :=
    fun q _ => (orderFormula_semantics env (rho 0) mul q top).mpr (Or.inl ht)
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hdomain := fun s => ForcingPairUnion.domain_semantics env rho G F s
  have hcheck : ∀ x nx, Checked top x nx →
      ForcingClassEvaluation.Predicate (ForcingPairUnion.domain rho G F) env nx := by
    intro x nx hn
    exact (hdomain nx).mpr (ForcingInfinity.check_hs hM (fun i => env (rho i)) hpres hG hNormal ht hn)
  obtain ⟨q,hq,hqz,beta,hbeta,hbound,nb,hnb,he⟩ :=
    ForcingOrdinalDecision.ordF_eq_check_le hM hpre htP htop hdomain hcheck sigma z rank
      ((hdomain sigma).mpr hHS) (code_mem hpres hd hp hz) hrank ho
  obtain ⟨cz,hcz,hzs⟩ := hz
  rcases (orderFormula_semantics env (rho 0) mul q z).mp hqz with hzEmpty | ⟨cq,cz',hqs,hzs',hqprod⟩
  · exact False.elim (ForcingWithTopCarrier.single_nonempty hzs hzEmpty)
  · have hczEq := ForcingWithTopCarrier.single_injective hzs' hzs
    subst cz'
    have hcq := ForcingProductPoset.coe_mem hpres.2.2.2.2.2 hq hqs
    obtain ⟨de,hdeX,s,hsY,hcqs⟩ := (hpres.2.2.2.2.1 cq).mp hcq
    have hde := (hpres.2.2.1 de).mp hdeX
    have hs := (hpres.2.2.2.1 s).mp hsY
    have hqCode : Code q de s := ⟨cq,hcqs,hqs⟩
    have hb := (code_le hqCode ⟨cz,hcz,hzs⟩).mp (Or.inr ⟨cq,cz,hqs,hzs,hqprod⟩)
    obtain ⟨zr,hzr⟩ := exists_code hM de p
    exact ⟨de,zr,beta,nb,hde,hb.1,hzr,hbeta,hbound,hnb,
      eq_at_root hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm hpres hG hF hp hRange hFix
        hs hb.2 hde hqCode hzr hsup (check_supported hM (fun i => env (rho i)) hpres ht hnb) he⟩
end Root

end PPAC.Migration.ForcingOrdinalRoot
