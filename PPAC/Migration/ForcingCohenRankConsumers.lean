/- Pinned CohenSelection fixed-root ordinal consumers (OrdinalCodes:352-412).
Reuse the SAME lifted predicate, actual rank graph, collected type and support.
The extraction step decodes an actual stronger non-top condition. -/
import PPAC.Migration.ForcingCohenSelection

namespace PPAC.Migration.ForcingCohenRankConsumers
ppac_model M in_universe u
open Source (Formula)
open ReplacementPredicates (paramsUp rel)
open ForcingSupportSize (Injection Small)
open ForcingProductFamily (Presentation actionFormula)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces forces)
open ForcingCohenConditions (Condition)
open ForcingSupportingRoot (Code code code_mem code_le exists_code)
open ForcingCheckName (Checked checkName)
open ForcingRawRank (Rank Ordinal)
open ForcingCohenSelection (liftRelation mapRel_lift)
set_option maxRecDepth 8192

def Monotone {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set)
    (S w X : M.Carrier .set) : Prop :=
  ∀ a d e, (Project.FirstOrderSemantics.reduct M).mem a X → Condition S w d → Condition S w e →
    (Project.FirstOrderSemantics.reduct M).MemberSubset d e → MapRel R env a d → MapRel R env a e

section Root
variable (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul I w : Fin k)
    (R : Formula (n+2)) (rp : Fin n → Fin k)
    {mu tower kappa unit mark H C incoming base K B root A fixing support X order ranks selection top : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers (env w) tower kappa)
    (hRow : ConstructionTowerHistory.Row tower kappa (env (rho 0)) (env mul) unit mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) unit)
    (hpres : Presentation (env (rho 0)) (env I) K B (env w) (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) mu (env F))
    (hroot : Injection (env (rho 0)) (env I) root)
    (hRange : ForcingStabilizerTransport.Image root (env (rho 0)) A)
    (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
variable (ht : ForcingWithTopCarrier.Empty top)
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) order X)
    (hRanks : ForcingOrdinalRanks.Ranks (liftRelation R rp (rho 0) I (rho 2) w) env X order (env (rho 6)) ranks)
    (hselection : ForcingCollectedName.Collected (liftRelation R rp (rho 0) I (rho 2) w) env X ranks (env (rho 6)) selection)
    (hFamily : ForcingOrdinalFixed.FixedFamily (fun i => env (rho i)) (env G) (env F) support X ranks)
    (hType : ForcingOrdinalFixed.Fixed (fun i => env (rho i)) (env G) (env F) support selection)
    (hsub : (Project.FirstOrderSemantics.reduct M).MemberSubset fixing support)
include hM hChoice hw hMu hI hD hMergers hRow hm hpres hG hF hroot hRange hFix ht hselection hsub

include hType hOrder hRanks in
theorem orderType_decide {d z : M.Carrier .set}
    (hd : Condition (env (rho 2)) (env w) d) (hz : Code z d root) :
    ∃ rank, Rank selection rank ∧ ForcingOrdinalRoot.RootDecision (orderFormula (rho 0) mul) env (env (rho 6)) (env (rho 2)) (env w) top selection root d rank := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  obtain ⟨rank,hrank⟩ := ForcingRawRank.exists_rank hM selection
  exact ⟨rank,hrank,ForcingOrdinalRoot.ordinal_decide_at_root hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hF hroot hRange hFix hd hz ht hType.1
      (fun pi hpi act hact => hType.2 pi (hsub pi hpi) act hact) hrank
      (ForcingOrdinalTransitivity.ordF_selectionType hM hpre hOrder hRanks hselection)⟩

include hFamily hOrder hRanks in
theorem rank_decide {d z a name theta ntheta : M.Carrier .set}
    (hd : Condition (env (rho 2)) (env w) d) (hz : Code z d root)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X) (han : PureKuratowski.PairMember M a name ranks)
    (hRa : MapRel R (fun j => env (rp j)) a d) (hntheta : Checked top theta ntheta)
    (htheta : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) selection ntheta z) :
    ∃ de zr beta nb, Condition (env (rho 2)) (env w) de ∧
      (Project.FirstOrderSemantics.reduct M).MemberSubset d de ∧ Code zr de root ∧ Ordinal beta ∧
      (Project.FirstOrderSemantics.reduct M).mem beta theta ∧ Checked top beta nb ∧ Forces true (orderFormula (rho 0) mul) env (env (rho 6)) name nb zr := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have hfixed := hFamily a ha name han
  obtain ⟨rank,hrank⟩ := ForcingRawRank.exists_rank hM name
  obtain ⟨de,zr,beta,nb,hde,hdd,hzr,hbeta,_,hnb,he⟩ :=
    ForcingOrdinalRoot.ordinal_decide_at_root hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm
      hpres hG hF hroot hRange hFix hd hz ht hfixed.1
      (fun pi hpi act hact => hfixed.2 pi (hsub pi hpi) act hact) hrank
      (ForcingOrdinalTransitivity.ordF_selectedRank hM hpre hOrder hRanks ha han)
  have hzrP := code_mem hpres hde hroot hzr
  have hle := (orderFormula_semantics env (rho 0) mul zr z).mpr
    ((code_le hzr hz).mpr ⟨hdd,ForcingDiagramPoset.le_refl hm hroot⟩)
  have hLift := (mapRel_lift R rp env (rho 0) I (rho 2) w a z).mpr
    ((ForcingCohenSelection.lift_coe hd hroot hz).mpr hRa)
  have hm := ForcingAtomicBasic.mem_mono hM hpre hzrP hle
    (ForcingOrdinalMembership.selectedRank_mem_selectionType hM hpre hselection ha han (code_mem hpres hd hroot hz) hLift)
  have hm' := (ForcingAtomicLaws.mem_congr_right hM hpre (ForcingAtomicBasic.eq_mono hM hpre hzrP hle htheta)).mp
    ((ForcingAtomicLaws.mem_congr_left hM hpre he).mp hm)
  have htP := (hpres.2.2.2.2.2 top).mpr (Or.inl ht)
  have htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q (env (rho 6)) → MapRel (orderFormula (rho 0) mul) env q top :=
    fun q _ => (orderFormula_semantics env (rho 0) mul q top).mpr (Or.inl ht)
  exact ⟨de,zr,beta,nb,hde,hdd,hzr,hbeta,(ForcingCheckReflection.mem_check_check hM hpre htP htop hzrP hnb hntheta).mp hm',hnb,he⟩

include hFamily in
theorem member_rank (hmono : Monotone R (fun j => env (rp j)) (env (rho 2)) (env w) X)
    {d z theta ntheta beta nb : M.Carrier .set}
    (hd : Condition (env (rho 2)) (env w) d) (hz : Code z d root)
    (hntheta : Checked top theta ntheta) (hnb : Checked top beta nb)
    (hbeta : (Project.FirstOrderSemantics.reduct M).mem beta theta)
    (htheta : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) selection ntheta z) :
    ∃ de zr a name, Condition (env (rho 2)) (env w) de ∧
      (Project.FirstOrderSemantics.reduct M).MemberSubset d de ∧ Code zr de root ∧
      (Project.FirstOrderSemantics.reduct M).mem a X ∧ PureKuratowski.PairMember M a name ranks ∧
      MapRel R (fun j => env (rp j)) a de ∧ Forces true (orderFormula (rho 0) mul) env (env (rho 6)) name nb zr := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have hzP := code_mem hpres hd hroot hz
  have htP := (hpres.2.2.2.2.2 top).mpr (Or.inl ht)
  have htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q (env (rho 6)) → MapRel (orderFormula (rho 0) mul) env q top :=
    fun q _ => (orderFormula_semantics env (rho 0) mul q top).mpr (Or.inl ht)
  have hmem := (ForcingAtomicLaws.mem_congr_right hM hpre htheta).mpr
    ((ForcingCheckReflection.mem_check_check hM hpre htP htop hzP hnb hntheta).mpr hbeta)
  obtain ⟨q,a,c,name,hq,hqz,ha,_,hc,han,hRc,hqc,he⟩ :=
    (ForcingOrdinalMembership.mem_selectionType hM (orderFormula (rho 0) mul) env (liftRelation R rp (rho 0) I (rho 2) w) env (order := X) (a := X) hselection hzP).mp
      hmem z hzP (hpre.1 z hzP)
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
    have hqroot := (code_le hqCode ⟨cz,hcz,hzs⟩).mp (Or.inr ⟨cq,cz,hqs,hzs,hqprod⟩)
    obtain ⟨df,sf,hdf,_,hcf,hRdf⟩ := (mapRel_lift R rp env (rho 0) I (rho 2) w a c).mp hRc
    have hqcf := (code_le hqCode hcf).mp ((orderFormula_semantics env (rho 0) mul q c).mp hqc)
    obtain ⟨zr,hzr⟩ := exists_code hM de root
    have hfixed := hFamily a ha name han
    exact ⟨de,zr,a,name,hde,hqroot.1,hzr,ha,han,hmono a df de ha hdf hde hqcf.1 hRdf,
      ForcingOrdinalRoot.eq_at_root hM hChoice env rho G F mul hw hMu hI hD hMergers hRow hm hpres hG hF
        hroot hRange hFix hs hqroot.2 hde hqCode hzr
        (fun pi hpi act hact => hfixed.2 pi (hsub pi hpi) act hact)
        (ForcingOrdinalRoot.check_supported hM (fun i => env (rho i)) hpres ht hnb)
        (ForcingAtomicBasic.eq_symm hM he)⟩
end Root


def monotone {n m : Nat} (R : Formula (n+2)) (rp : Fin n → Fin m) (S w X : Fin m) : Formula m :=
  let up : Fin m → Fin (m+3) := fun i => i.castSucc.castSucc.castSucc
  let a := (Fin.last m).castSucc.castSucc
  let d := (Fin.last (m+1)).castSucc
  let e := Fin.last (m+2)
  .all (.all (.all ((Formula.mem a (up X)).imp
    ((ForcingCohenConditions.condition (up S) (up w) d).imp
      ((ForcingCohenConditions.condition (up S) (up w) e).imp
        ((Source.SetLanguage.subset d e).imp ((rel R (fun j => up (rp j)) a d).imp
          (rel R (fun j => up (rp j)) a e))))))))

theorem monotone_semantics {n m : Nat} (R : Formula (n+2)) (rp : Fin n → Fin m)
    (env : Fin m → M.Carrier .set) (S w X : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (monotone R rp S w X) ↔
      Monotone R (fun j => env (rp j)) (env S) (env w) (env X) := by
  simp only [monotone,Monotone,Formula.Realize,ForcingCohenConditions.condition_semantics (M := M),
    ForcingLabelPermutations.subset_semantics (M := M),ForcingMapConditions.rel_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

end PPAC.Migration.ForcingCohenRankConsumers
