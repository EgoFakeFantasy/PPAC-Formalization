/- Pinned EquivariantMixing.mem_equivariantMix / eq_equivariantMix_at.
Consumer: Models.LocalQuotients.support_descent. The family and activations
are internal graphs; all conditions and raw names are quantified internally.
The existing atomic recursion and regularity laws supply the source proof. -/
import PPAC.Migration.ForcingMixName

namespace PPAC.Migration.ForcingMixLaws
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingMixName (Mix)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def Activations (P J a : M.Carrier .set) : Prop :=
  ∀ i t, (Definitional.Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i t a → (Definitional.Project.FirstOrderSemantics.reduct M).mem t P

def ActiveMember {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set)
    (P J f a nu p : M.Carrier .set) : Prop :=
  ∃ i sigma t, (Definitional.Project.FirstOrderSemantics.reduct M).mem i J ∧
    PureKuratowski.PairMember M i sigma f ∧ PureKuratowski.PairMember M i t a ∧
    MapRel R env p t ∧ Forces false R env P nu sigma p

def Regular {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set)
    (P J f a nu p : M.Carrier .set) : Prop :=
  ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
    ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel R env r q ∧
      ActiveMember R env P J f a nu r

theorem mem_mix (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {env : Fin n → M.Carrier .set} {P J f a name nu p : M.Carrier .set}
    (hpre : PreorderOn R env P) (ha : Activations P J a) (hn : Mix R env P J f a name)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) :
    Forces false R env P nu name p ↔ Regular R env P J f a nu p := by
  constructor
  · intro hm q hq hqp
    obtain ⟨r,child,c,hr,hrq,hc,he,hrc,heq⟩ :=
      ((ForcingAtomicRelations.mem_iff hM R env P nu name p).mp hm).2 q hq hqp
    obtain ⟨_,i,sigma,t,d,hi,hf,hat,_,hct,hmem⟩ := (ForcingMixName.edge_mix hM hn child c).mp he
    exact ⟨r,hr,hrq,i,sigma,t,hi,hf,hat,hpre.2 r c t hr hc (ha i t hi hat) hrc hct,
      (ForcingAtomicLaws.mem_congr_left hM hpre heq).mpr
        (ForcingAtomicBasic.mem_mono hM hpre hr hrc hmem)⟩
  · intro h
    apply (ForcingAtomicRelations.mem_iff hM R env P nu name p).mpr
    refine ⟨hp,?_⟩
    intro q hq hqp
    obtain ⟨r,hr,hrq,i,sigma,t,hi,hf,hat,hrt,hm⟩ := h q hq hqp
    obtain ⟨s,child,c,hs,hsr,hc,he,hsc,heq⟩ :=
      ((ForcingAtomicRelations.mem_iff hM R env P nu sigma r).mp hm).2 r hr (hpre.1 r hr)
    have he' := (ForcingMixName.edge_mix hM hn child s).mpr
      ⟨hs,i,sigma,t,c,hi,hf,hat,he,hpre.2 s r t hs hr (ha i t hi hat) hsr hrt,
        ForcingAtomicBasic.mem_of_edge_eq hM hpre hc hsc he (ForcingAtomicBasic.eq_refl hM hpre child s hs)⟩
    exact ⟨s,child,s,hs,hpre.2 s r q hs hr hq hsr hrq,hs,he',hpre.1 s hs,heq⟩

def Coherent {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set)
    (P J f a : M.Carrier .set) : Prop :=
  ∀ i j sigma tau s t p, (Definitional.Project.FirstOrderSemantics.reduct M).mem i J →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem j J →
    PureKuratowski.PairMember M i sigma f → PureKuratowski.PairMember M j tau f →
    PureKuratowski.PairMember M i s a → PureKuratowski.PairMember M j t a →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem p P →
    MapRel R env p s → MapRel R env p t → Forces true R env P sigma tau p

theorem eq_at (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {env : Fin n → M.Carrier .set} {P J f a name i sigma t : M.Carrier .set}
    (hpre : PreorderOn R env P) (ha : Activations P J a) (hn : Mix R env P J f a name)
    (hcoh : Coherent R env P J f a) (hi : (Definitional.Project.FirstOrderSemantics.reduct M).mem i J)
    (hf : PureKuratowski.PairMember M i sigma f) (hat : PureKuratowski.PairMember M i t a) :
    Forces true R env P name sigma t := by
  have ht := ha i t hi hat
  have same nu q (hq : (Definitional.Project.FirstOrderSemantics.reduct M).mem q P)
      (hqt : MapRel R env q t) : Forces false R env P nu name q ↔ Forces false R env P nu sigma q := by
    constructor
    · intro hm
      apply ForcingAtomicBasic.mem_of_dense hM hpre hq
      intro r hr hrq
      obtain ⟨s,hs,hsr,j,tau,b,hj,hfj,haj,hsb,hmem⟩ := (mem_mix hM hpre ha hn hq).mp hm r hr hrq
      exact ⟨s,hs,hsr,(ForcingAtomicLaws.mem_congr_right hM hpre
        (hcoh j i tau sigma b t s hj hi hfj hf haj hat hs hsb
          (hpre.2 s q t hs hq ht (hpre.2 s r q hs hr hq hsr hrq) hqt))).mp hmem⟩
    · intro hm
      apply (mem_mix hM hpre ha hn hq).mpr
      intro r hr hrq
      exact ⟨r,hr,hpre.1 r hr,i,sigma,t,hi,hf,hat,hpre.2 r q t hr hq ht hrq hqt,
        ForcingAtomicBasic.mem_mono hM hpre hr hrq hm⟩
  apply (ForcingAtomicRelations.eq_iff hM R env P name sigma t).mpr
  refine ⟨ht,?_,?_⟩
  · intro nu c hc he q hq hqt hqc
    exact (same nu q hq hqt).mp
      (ForcingAtomicBasic.mem_of_edge_eq hM hpre hc hqc he (ForcingAtomicBasic.eq_refl hM hpre nu q hq))
  · intro nu c hc he q hq hqt hqc
    exact (same nu q hq hqt).mpr
      (ForcingAtomicBasic.mem_of_edge_eq hM hpre hc hqc he (ForcingAtomicBasic.eq_refl hM hpre nu q hq))

end PPAC.Migration.ForcingMixLaws

