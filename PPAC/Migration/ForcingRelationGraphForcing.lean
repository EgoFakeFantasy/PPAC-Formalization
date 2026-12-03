/- Fixed TailGraphs.BinaryRelation.mem_graph.
The witnesses remain actual HS names; the graph is the constructed collected set.
No generic filter, external quotient or function is substituted for the graph. -/
import PPAC.Migration.ForcingRelationGraphSupport

namespace PPAC.Migration.ForcingRelationGraphForcing
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingAtomicRelations (Forces forces)
open ForcingMapConditions (MapRel)
open ForcingHS (HS)
open ForcingOrderedPairName (OrderedPairName)
open ForcingRelationGraphSupport (relation relation_semantics)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def Holds {n : Nat} (Q : Formula (n+3)) (env : Fin n → M.Carrier .set)
    (p x y : M.Carrier .set) : Prop :=
  Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem
    (Fin.lastCases y (Fin.lastCases x (Fin.lastCases p env))) Q

def Monotone {n : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (env : Fin n → M.Carrier .set) (P G F : M.Carrier .set) : Prop :=
  ∀ p q x y, (Definitional.Project.FirstOrderSemantics.reduct M).mem p P →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
    HS A env G P F x → HS A env G P F y → Holds Q env p x y → Holds Q env q x y

def Congruent {n : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (env : Fin n → M.Carrier .set) (P G F : M.Carrier .set) : Prop :=
  ∀ p x y x' y', HS A env G P F x → HS A env G P F y →
    HS A env G P F x' → HS A env G P F y' →
    Forces true R env P x x' p → Forces true R env P y y' p →
    (Holds Q env p x y ↔ Holds Q env p x' y')

def DensePairs {n : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (env : Fin n → M.Carrier .set) (P G F t X Y nu p : M.Carrier .set) : Prop :=
  ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
    ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel R env r q ∧
      ∃ x y a, HS A env G P F x ∧ HS A env G P F y ∧ OrderedPairName t x y a ∧
        Forces false R env P x X r ∧ Forces false R env P y Y r ∧ Holds Q env r x y ∧
        Forces true R env P nu a r

theorem mem_graph (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R A : Formula (n+2)) (Q : Formula (n+3)) (env : Fin n → M.Carrier .set)
    (P G F t X Y : Fin n) {name nu p : M.Carrier .set}
    (hpre : ForcingAtomicBasic.PreorderOn R env (env P))
    (ht : (Definitional.Project.FirstOrderSemantics.reduct M).mem (env t) (env P))
    (htop : ∀ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r (env P) → MapRel R env r (env t))
    (hX : HS A env (env G) (env P) (env F) (env X))
    (hY : HS A env (env G) (env P) (env F) (env Y))
    (hmono : Monotone R A Q env (env P) (env G) (env F))
    (hcongr : Congruent R A Q env (env P) (env G) (env F))
    (hgraph : ForcingRelationGraph.Graph R Q env P t X Y name)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p (env P)) :
    Forces false R env (env P) nu name p ↔
      DensePairs R A Q env (env P) (env G) (env F) (env t) (env X) (env Y) nu p := by
  constructor
  · intro h q hq hqp
    obtain ⟨r,a,c,hr,hrq,hc,he,hrc,heq⟩ :=
      ((ForcingAtomicRelations.mem_iff hM R env (env P) nu name p).mp h).2 q hq hqp
    obtain ⟨_,x,b,y,d,hxe,hye,hpair,hMX,hMY,hQ⟩ :=
      (ForcingRelationGraph.edge_graph hM R Q env P t X Y hgraph a c).mp he
    have hx := ForcingHS.child hX hxe
    have hy := ForcingHS.child hY hye
    exact ⟨r,hr,hrq,x,y,a,hx,hy,hpair,
      ForcingAtomicBasic.mem_mono hM hpre hr hrc hMX,
      ForcingAtomicBasic.mem_mono hM hpre hr hrc hMY,
      hmono c r x y hc hr hrc hx hy hQ,heq⟩
  · intro h
    apply (ForcingAtomicRelations.mem_iff hM R env (env P) nu name p).mpr
    refine ⟨hp,?_⟩
    intro q hq hqp
    obtain ⟨r,hr,hrq,x,y,a,hx,hy,ha,hMX,hMY,hQ,he⟩ := h q hq hqp
    obtain ⟨s,sigma,c,hs,hsr,hc,hscEdge,hsc,hxs⟩ :=
      ((ForcingAtomicRelations.mem_iff hM R env (env P) x (env X) r).mp hMX).2 r hr (hpre.1 r hr)
    obtain ⟨v,tau,d,hv,hvs,hd,htdEdge,hvd,hyt⟩ :=
      ((ForcingAtomicRelations.mem_iff hM R env (env P) y (env Y) r).mp hMY).2 s hs hsr
    have hvr := hpre.2 v s r hv hs hr hvs hsr
    have hvc := hpre.2 v s c hv hs hc hvs hsc
    have hxs' := ForcingAtomicBasic.eq_mono hM hpre hv hvs hxs
    have hSigma := ForcingHS.child hX hscEdge
    have hTau := ForcingHS.child hY htdEdge
    obtain ⟨b,hb⟩ := ForcingOrderedPairName.exists_orderedPairName hM (env t) sigma tau
    have hEdge : PureKuratowski.PairMember M b v name :=
      (ForcingRelationGraph.edge_graph hM R Q env P t X Y hgraph b v).mpr
        ⟨hv,sigma,c,tau,d,hscEdge,htdEdge,hb,
          ForcingAtomicBasic.mem_of_edge_eq hM hpre hc hvc hscEdge (ForcingAtomicBasic.eq_refl hM hpre sigma v hv),
          ForcingAtomicBasic.mem_of_edge_eq hM hpre hd hvd htdEdge (ForcingAtomicBasic.eq_refl hM hpre tau v hv),
          (hcongr v x y sigma tau hx hy hSigma hTau hxs' hyt).mp (hmono r v x y hr hv hvr hx hy hQ)⟩
    have he' := ForcingAtomicLaws.eq_trans hM hpre (ForcingAtomicBasic.eq_mono hM hpre hv hvr he)
      (ForcingOrderedPairForcing.eq_opair_congr hM hpre ht htop ha hb hxs' hyt)
    exact ⟨v,b,v,hv,hpre.2 v r q hv hr hq hvr hrq,hv,hEdge,hpre.1 v hv,he'⟩


def monotone {n m : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (base : Fin n → Fin m) (P G F : Fin m) : Formula m :=
  (Formula.all (Formula.all (Formula.all (Formula.all ((Formula.mem (Fin.last (m+0)).castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc).imp
    ((Formula.mem (Fin.last (m+1)).castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc).imp
    ((ReplacementPredicates.rel R (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+0)).castSucc.castSucc.castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3))).imp
    ((relation Q (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+0)).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))).imp
    (relation Q (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3)))))))))))))

def congruent {n m : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (base : Fin n → Fin m) (P G F : Fin m) : Formula m :=
  (Formula.all (Formula.all (Formula.all (Formula.all (Formula.all ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))).imp
    ((forces true R (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (P).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc (Fin.last (m+0)).castSucc.castSucc.castSucc.castSucc).imp
    ((forces true R (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (P).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+4)) (Fin.last (m+0)).castSucc.castSucc.castSucc.castSucc).imp
    ((relation Q (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (m+0)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc).iff
    (relation Q (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (m+0)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc (Fin.last (m+4)))))))))))))))

def Regular {n : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (env : Fin n → M.Carrier .set) (P G F : M.Carrier .set) : Prop :=
  ∀ p x y, (Definitional.Project.FirstOrderSemantics.reduct M).mem p P →
    HS A env G P F x → HS A env G P F y →
    (∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
      ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel R env r q ∧ Holds Q env r x y) →
    Holds Q env p x y

theorem pair_mem_graph (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R A : Formula (n+2)) (Q : Formula (n+3)) (env : Fin n → M.Carrier .set)
    (P G F t X Y : Fin n) {name x y a p : M.Carrier .set}
    (hpre : ForcingAtomicBasic.PreorderOn R env (env P))
    (ht : (Definitional.Project.FirstOrderSemantics.reduct M).mem (env t) (env P))
    (htop : ∀ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r (env P) → MapRel R env r (env t))
    (hX : HS A env (env G) (env P) (env F) (env X))
    (hY : HS A env (env G) (env P) (env F) (env Y))
    (hmono : Monotone R A Q env (env P) (env G) (env F))
    (hcongr : Congruent R A Q env (env P) (env G) (env F))
    (hregular : Regular R A Q env (env P) (env G) (env F))
    (hgraph : ForcingRelationGraph.Graph R Q env P t X Y name)
    (hx : HS A env (env G) (env P) (env F) x) (hy : HS A env (env G) (env P) (env F) y)
    (ha : OrderedPairName (env t) x y a)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p (env P)) :
    Forces false R env (env P) a name p ↔
      Forces false R env (env P) x (env X) p ∧ Forces false R env (env P) y (env Y) p ∧ Holds Q env p x y := by
  rw [mem_graph hM R A Q env P G F t X Y hpre ht htop hX hY hmono hcongr hgraph hp]
  constructor
  · intro h
    have hd : ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q (env P) → MapRel R env q p →
        ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r (env P) ∧ MapRel R env r q ∧
          Forces false R env (env P) x (env X) r ∧ Forces false R env (env P) y (env Y) r ∧ Holds Q env r x y := by
      intro q hq hqp
      obtain ⟨r,hr,hrq,u,v,b,hu,hv,hb,hU,hV,hQ,he⟩ := h q hq hqp
      obtain ⟨hxu,hyv⟩ := (ForcingOrderedPairForcing.eq_opair_iff hM hpre ht htop ha hb).mp he
      exact ⟨r,hr,hrq,(ForcingAtomicLaws.mem_congr_left hM hpre hxu).mpr hU,
        (ForcingAtomicLaws.mem_congr_left hM hpre hyv).mpr hV,
        (hcongr r x y u v hx hy hu hv hxu hyv).mpr hQ⟩
    refine ⟨ForcingAtomicBasic.mem_of_dense hM hpre hp ?_,ForcingAtomicBasic.mem_of_dense hM hpre hp ?_,
      hregular p x y hp hx hy ?_⟩
    · intro q hq hqp
      obtain ⟨r,hr,hrq,hX,_,_⟩ := hd q hq hqp
      exact ⟨r,hr,hrq,hX⟩
    · intro q hq hqp
      obtain ⟨r,hr,hrq,_,hY,_⟩ := hd q hq hqp
      exact ⟨r,hr,hrq,hY⟩
    · intro q hq hqp
      obtain ⟨r,hr,hrq,_,_,hQ⟩ := hd q hq hqp
      exact ⟨r,hr,hrq,hQ⟩
  · rintro ⟨hMX,hMY,hQ⟩ q hq hqp
    exact ⟨q,hq,hpre.1 q hq,x,y,a,hx,hy,ha,
      ForcingAtomicBasic.mem_mono hM hpre hq hqp hMX,ForcingAtomicBasic.mem_mono hM hpre hq hqp hMY,
      hmono p q x y hp hq hqp hx hy hQ,ForcingAtomicBasic.eq_refl hM hpre a q hq⟩

def regular {n m : Nat} (R A : Formula (n+2)) (Q : Formula (n+3))
    (base : Fin n → Fin m) (P G F : Fin m) : Formula m :=
  (Formula.all (Formula.all (Formula.all ((Formula.mem (Fin.last (m+0)).castSucc.castSucc (P).castSucc.castSucc.castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc).imp
    ((ForcingHS.hs A (fun j => (base j).castSucc.castSucc.castSucc) (G).castSucc.castSucc.castSucc (P).castSucc.castSucc.castSucc (F).castSucc.castSucc.castSucc (Fin.last (m+2))).imp
    ((Formula.all ((Formula.mem (Fin.last (m+3)) (P).castSucc.castSucc.castSucc.castSucc).imp
    ((ReplacementPredicates.rel R (fun j => (base j).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+3)) (Fin.last (m+0)).castSucc.castSucc.castSucc).imp
    (Formula.ex ((Formula.mem (Fin.last (m+4)) (P).castSucc.castSucc.castSucc.castSucc.castSucc).conj
    ((ReplacementPredicates.rel R (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (m+4)) (Fin.last (m+3)).castSucc).conj
    (relation Q (fun j => (base j).castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (m+4)) (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc))))))).imp
    (relation Q (fun j => (base j).castSucc.castSucc.castSucc) (Fin.last (m+0)).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))))))))))

end PPAC.Migration.ForcingRelationGraphForcing
