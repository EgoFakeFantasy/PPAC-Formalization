/- Pinned OrdinalCodes.selectionType_decide:180, ordF_not_mem_self:202,
selectedRank_eq_iff:212 and selectedRank_decide:229. Consumes the accepted
exact rank graph, its actual HS producer and full internal ordinal decision. -/
import PPAC.Migration.ForcingOrdinalDecision

namespace PPAC.Migration.ForcingOrdinalCoding
ppac_model M in_universe u
open Source (Formula)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingCheckName (Checked checkName)
open ForcingClassEvaluation (Predicate)
open ForcingHS (HS)
open ForcingOrdinalRanks (Ranks)
open ForcingOrdinalTransitivity (OrdF)
set_option maxRecDepth 8192

section Consumers
variable (hM : FirstOrder.Theory.Models M nativeZF) {k j : Nat}
    {L : Formula (k+2)} {H : Formula (k+1)} {lp : Fin k → M.Carrier .set}
    {A : Formula (j+2)} {ap : Fin j → M.Carrier .set} {P top G F : M.Carrier .set}
    (hpre : PreorderOn L lp P) (ht : (Project.FirstOrderSemantics.reduct M).mem top P)
    (htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q top)
    (hdomain : ∀ s, Predicate H lp s ↔ HS A ap G P F s)
    (hcheck : ∀ x nx, Checked top x nx → Predicate H lp nx)
include hM hpre ht htop hdomain hcheck

theorem ordF_not_mem_self {sigma p : M.Carrier .set} (hs : Predicate H lp sigma)
    (ho : OrdF L H lp P p sigma) : ¬Forces false L lp P sigma sigma p := by
  intro hm
  have hp := ForcingAtomicBasic.condition hM hm
  obtain ⟨a,hra⟩ := ForcingRawRank.exists_rank hM sigma
  obtain ⟨q,hq,hqp,beta,hbeta,_,nb,hnb,he⟩ :=
    ForcingOrdinalDecision.ordF_eq_check_le hM hpre ht htop hdomain hcheck sigma p a hs hp hra ho
  have hqq := (ForcingAtomicLaws.mem_congr_right hM hpre he).mp
    ((ForcingAtomicLaws.mem_congr_left hM hpre he).mp (ForcingAtomicBasic.mem_mono hM hpre hq hqp hm))
  exact ForcingOrdinalDecision.ordinal_irrefl hM hbeta
    ((ForcingCheckReflection.mem_check_check hM hpre ht htop hq hnb hnb).mp hqq)

theorem selectedRank_eq_iff {n : Nat} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}
    {X order history a b na nb p : M.Carrier .set}
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder
      (KuratowskiZF.interpretation hM) order X)
    (hRanks : Ranks R rp X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X) (hb : (Project.FirstOrderSemantics.reduct M).mem b X)
    (hna : PureKuratowski.PairMember M a na history) (hnb : PureKuratowski.PairMember M b nb history)
    (hsa : Predicate H lp na) (hsb : Predicate H lp nb)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) (hRa : MapRel R rp a p) (hRb : MapRel R rp b p) :
    Forces true L lp P na nb p ↔ a = b := by
  constructor
  · intro he
    rcases hOrder.compare ha hb with hab | hab | hba
    · exact (ModelTransfer.extensionality hM).eq_of_same_members a b hab
    · have hm := ForcingOrdinalMembership.selectedRank_mem_selectedRank hM hpre hRanks ha hb hna hnb hab hp hRa
      exact False.elim (ordF_not_mem_self hM hpre ht htop hdomain hcheck hsa
        (ForcingOrdinalTransitivity.ordF_selectedRank hM hpre hOrder hRanks ha hna)
        ((ForcingAtomicLaws.mem_congr_right hM hpre he).mpr hm))
    · have hm := ForcingOrdinalMembership.selectedRank_mem_selectedRank hM hpre hRanks hb ha hnb hna hba hp hRb
      exact False.elim (ordF_not_mem_self hM hpre ht htop hdomain hcheck hsb
        (ForcingOrdinalTransitivity.ordF_selectedRank hM hpre hOrder hRanks hb hnb)
        ((ForcingAtomicLaws.mem_congr_right hM hpre he).mp hm))
  · intro he
    subst b
    obtain ⟨value,_,hv⟩ := hRanks.1.2 a ha
    have heq : na = nb := (hv na hna).trans (hv nb hnb).symm
    exact heq ▸ ForcingAtomicBasic.eq_refl hM hpre na p hp
end Consumers

end PPAC.Migration.ForcingOrdinalCoding
