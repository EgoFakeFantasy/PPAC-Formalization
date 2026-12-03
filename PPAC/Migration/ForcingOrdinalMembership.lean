/- Pinned OrdinalCodes.mem_selectedRank/mem_selectionType and their
selected-member/initial-segment consequences. Uses the SAME actual rank
function, original dense atomic forcing, and internal set-coded indices. -/
import PPAC.Migration.ForcingOrdinalFixed
import PPAC.Migration.ForcingPowerName

namespace PPAC.Migration.ForcingOrdinalMembership
ppac_model M in_universe u
open Source (Formula)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingCollectedName (Collected)
open ForcingOrdinalRanks (Ranks)
set_option maxRecDepth 8192

/-- The predecessor restriction is present exactly for rank membership. -/
def Before (initial : Bool) (order a b : M.Carrier .set) : Prop :=
  if initial then PureKuratowski.PairMember M b a order else True

/-- Dense selected predecessor witnesses, retaining actual graph values. -/
def Dense {k n : Nat} (initial : Bool) (L : Formula (k+2)) (lp : Fin k → M.Carrier .set)
    (R : Formula (n+2)) (rp : Fin n → M.Carrier .set) (P X order history a nu p : M.Carrier .set) : Prop :=
  ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q p →
    ∃ r b c child, (Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel L lp r q ∧
      (Project.FirstOrderSemantics.reduct M).mem b X ∧ Before initial order a b ∧
      (Project.FirstOrderSemantics.reduct M).mem c P ∧ PureKuratowski.PairMember M b child history ∧
      MapRel R rp b c ∧ MapRel L lp r c ∧ Forces true L lp P nu child r

theorem rank_edges (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {rp : Fin n → M.Carrier .set} {P X order history a name : M.Carrier .set}
    (hRanks : Ranks R rp X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X)
    (han : PureKuratowski.PairMember M a name history) (child c : M.Carrier .set) :
    PureKuratowski.PairMember M child c name ↔
      (Project.FirstOrderSemantics.reduct M).mem c P ∧ ∃ b,
        (Project.FirstOrderSemantics.reduct M).mem b X ∧ Before true order a b ∧
        PureKuratowski.PairMember M b child history ∧ MapRel R rp b c := by
  obtain ⟨J,hJ⟩ := ZF.exists_wellOrderPredecessorSet (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) order X a
  have hc := ForcingOrdinalFixed.rank_collected hM hRanks ha han hJ
  rw [ForcingCollectedName.edge_collected hM hc child c]
  constructor
  · rintro ⟨hp,b,hb,hbc,hR⟩
    exact ⟨hp,b,((hJ b).mp hb).1,((hJ b).mp hb).2,hbc,hR⟩
  · rintro ⟨hp,b,hb,hba,hbc,hR⟩
    exact ⟨hp,b,(hJ b).mpr ⟨hb,hba⟩,hbc,hR⟩

theorem mem_of_edges (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (initial : Bool) (L : Formula (k+2)) (lp : Fin k → M.Carrier .set)
    (R : Formula (n+2)) (rp : Fin n → M.Carrier .set)
    {P X order history a name nu p : M.Carrier .set}
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P)
    (hEdges : ∀ child c, PureKuratowski.PairMember M child c name ↔
      (Project.FirstOrderSemantics.reduct M).mem c P ∧ ∃ b,
        (Project.FirstOrderSemantics.reduct M).mem b X ∧ Before initial order a b ∧
        PureKuratowski.PairMember M b child history ∧ MapRel R rp b c) :
    Forces false L lp P nu name p ↔ Dense initial L lp R rp P X order history a nu p := by
  rw [ForcingAtomicRelations.mem_iff hM]
  constructor
  · intro h q hq hqp
    obtain ⟨r,child,c,hr,hrq,hc,he,hrc,heq⟩ := h.2 q hq hqp
    obtain ⟨_,b,hb,hba,hbc,hR⟩ := (hEdges child c).mp he
    exact ⟨r,b,c,child,hr,hrq,hb,hba,hc,hbc,hR,hrc,heq⟩
  · intro h
    refine ⟨hp,?_⟩
    intro q hq hqp
    obtain ⟨r,b,c,child,hr,hrq,hb,hba,hc,hbc,hR,hrc,heq⟩ := h q hq hqp
    exact ⟨r,child,c,hr,hrq,hc,(hEdges child c).mpr ⟨hc,b,hb,hba,hbc,hR⟩,hrc,heq⟩

theorem mem_selectedRank (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (L : Formula (k+2)) (lp : Fin k → M.Carrier .set) (R : Formula (n+2)) (rp : Fin n → M.Carrier .set)
    {P X order history a name nu p : M.Carrier .set}
    (hRanks : Ranks R rp X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X)
    (han : PureKuratowski.PairMember M a name history)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) :
    Forces false L lp P nu name p ↔ Dense true L lp R rp P X order history a nu p :=
  mem_of_edges hM true L lp R rp hp (rank_edges hM hRanks ha han)

theorem mem_selectionType (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (L : Formula (k+2)) (lp : Fin k → M.Carrier .set) (R : Formula (n+2)) (rp : Fin n → M.Carrier .set)
    {P X order history a name nu p : M.Carrier .set}
    (hn : Collected R rp X history P name)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) :
    Forces false L lp P nu name p ↔ Dense false L lp R rp P X order history a nu p := by
  apply mem_of_edges hM false L lp R rp hp
  intro child c
  rw [ForcingCollectedName.edge_collected hM hn child c]
  simp only [ForcingCollectedName.Admissible,Before,Bool.false_eq_true,ite_false,true_and]

theorem selectedRank_mem_selectionType (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}
    {P X history selection a name p : M.Carrier .set}
    (hpre : PreorderOn L lp P) (hn : Collected R rp X history P selection)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X)
    (han : PureKuratowski.PairMember M a name history)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) (hR : MapRel R rp a p) :
    Forces false L lp P name selection p :=
  ForcingAtomicBasic.mem_of_edge_eq hM hpre hp (hpre.1 p hp)
    ((ForcingCollectedName.edge_collected hM hn name p).mpr ⟨hp,a,ha,han,hR⟩)
    (ForcingAtomicBasic.eq_refl hM hpre name p hp)

theorem selectedRank_mem_selectedRank (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}
    {P X order history a b na nb p : M.Carrier .set}
    (hpre : PreorderOn L lp P) (hRanks : Ranks R rp X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X) (hb : (Project.FirstOrderSemantics.reduct M).mem b X)
    (hna : PureKuratowski.PairMember M a na history) (hnb : PureKuratowski.PairMember M b nb history)
    (hab : PureKuratowski.PairMember M a b order)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) (hR : MapRel R rp a p) :
    Forces false L lp P na nb p :=
  ForcingAtomicBasic.mem_of_edge_eq hM hpre hp (hpre.1 p hp)
    ((rank_edges hM hRanks hb hnb na p).mpr ⟨hp,a,ha,hab,hna,hR⟩)
    (ForcingAtomicBasic.eq_refl hM hpre na p hp)

/-- Source initial-segment inclusion, already for every internal candidate name. -/
theorem rank_inclusion (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}
    {P X order history a b na nb nu p : M.Carrier .set}
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder
      (KuratowskiZF.interpretation hM) order X)
    (hRanks : Ranks R rp X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X) (hb : (Project.FirstOrderSemantics.reduct M).mem b X)
    (hna : PureKuratowski.PairMember M a na history) (hnb : PureKuratowski.PairMember M b nb history)
    (hab : a = b ∨ PureKuratowski.PairMember M a b order)
    (hm : Forces false L lp P nu na p) : Forces false L lp P nu nb p := by
  rcases hab with hab | hab
  · subst b
    have hn := ForcingConditionGraphs.function_unique hRanks.1 hna hnb
    exact hn ▸ hm
  · have hp := ForcingAtomicBasic.condition hM hm
    apply (mem_selectedRank hM L lp R rp hRanks hb hnb hp).mpr
    intro q hq hqp
    obtain ⟨r,c,d,child,hr,hrq,hc,hca,hd,hcc,hR,hrd,heq⟩ :=
      (mem_selectedRank hM L lp R rp hRanks ha hna hp).mp hm q hq hqp
    exact ⟨r,c,d,child,hr,hrq,hc,hOrder.trans hc ha hb hca hab,hd,hcc,hR,hrd,heq⟩

theorem type_inclusion (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {R : Formula (n+2)} {rp : Fin n → M.Carrier .set}
    {P X order history a na selection nu p : M.Carrier .set}
    (hRanks : Ranks R rp X order P history) (hs : Collected R rp X history P selection)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X)
    (hna : PureKuratowski.PairMember M a na history)
    (hm : Forces false L lp P nu na p) : Forces false L lp P nu selection p := by
  have hp := ForcingAtomicBasic.condition hM hm
  apply (mem_selectionType hM L lp R rp (order := order) (a := a) hs hp).mpr
  intro q hq hqp
  obtain ⟨r,c,d,child,hr,hrq,hc,_,hd,hcc,hR,hrd,heq⟩ :=
    (mem_selectedRank hM L lp R rp hRanks ha hna hp).mp hm q hq hqp
  exact ⟨r,c,d,child,hr,hrq,hc,True.intro,hd,hcc,hR,hrd,heq⟩

end PPAC.Migration.ForcingOrdinalMembership
