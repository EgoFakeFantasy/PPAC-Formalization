/- Pinned LocalQuotients.labelSet_subsetBound:247 and
normalized_subset_labelSet:270. Consume the actual labelSet and the existing
PowerName bound/atomic forcing equations; no rank or support restriction. -/
import PPAC.Migration.ForcingLabelSet

namespace PPAC.Migration.ForcingLabelBound
ppac_model M in_universe u
open Source (Formula)
open ForcingLabelNames (Label)
open ForcingLabelSet (LabelSet)
open ForcingPowerName (Bound Subset SubsetF)
open ForcingMapConditions (MapRel)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Entry (W I K c t b z : M.Carrier .set) : Prop :=
  ∃ child j p, (Project.FirstOrderSemantics.reduct M).mem j I ∧ Label W K c t j b child ∧
    (Project.FirstOrderSemantics.reduct M).mem p W ∧ PureKuratowski.Code M z child p

def entry {k : Nat} (W I K c t b z : Fin k) : Formula k :=
  .ex (.ex (.ex ((Formula.mem (Fin.last (k+1)).castSucc I.castSucc.castSucc.castSucc).conj
    ((ForcingLabelNames.label W.castSucc.castSucc.castSucc K.castSucc.castSucc.castSucc
      c.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc (Fin.last (k+1)).castSucc
      b.castSucc.castSucc.castSucc (Fin.last k).castSucc.castSucc).conj
        ((Formula.mem (Fin.last (k+2)) W.castSucc.castSucc.castSucc).conj
          (PairSyntax.ordered z.castSucc.castSucc.castSucc (Fin.last k).castSucc.castSucc (Fin.last (k+2))))))))

theorem entry_semantics {k : Nat} (env : Fin k → M.Carrier .set) (W I K c t b z : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (entry W I K c t b z) ↔
      Entry (env W) (env I) (env K) (env c) (env t) (env b) (env z) := by
  simp only [entry,Entry,Formula.Realize,ForcingLabelNames.label_semantics (M := M),KuratowskiZF.source_code,
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

/-- Exact raw collect of every label with every condition, without a rank cutoff. -/
def LabelBound (W I K c t b B : M.Carrier .set) : Prop :=
  ∀ z, (Project.FirstOrderSemantics.reduct M).mem z B ↔ Entry W I K c t b z

def labelBound {k : Nat} (W I K c t b B : Fin k) : Formula k :=
  .all ((Formula.mem (Fin.last k) B.castSucc).iff
    (entry W.castSucc I.castSucc K.castSucc c.castSucc t.castSucc b.castSucc (Fin.last k)))

theorem labelBound_semantics {k : Nat} (env : Fin k → M.Carrier .set) (W I K c t b B : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (labelBound W I K c t b B) ↔
      LabelBound (env W) (env I) (env K) (env c) (env t) (env b) (env B) := by
  simp only [labelBound,LabelBound,Source.Formula.iff,Formula.Realize,entry_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h z => ⟨(h z).1,(h z).2⟩,fun h z => ⟨(h z).mp,(h z).mpr⟩⟩

theorem bound_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {W I K c t b sigma B : M.Carrier .set} (hs : LabelSet W I K c t b sigma) :
    Bound W sigma B ↔ LabelBound W I K c t b B := by
  constructor
  · intro hb z
    constructor
    · intro hz
      obtain ⟨child,d,he,p,hp,hcode⟩ := (hb z).mp hz
      obtain ⟨_,j,hj,hl⟩ := (ForcingLabelSet.edge_labelSet hM hs child d).mp he
      exact ⟨child,j,p,hj,hl,hp,hcode⟩
    · rintro ⟨child,j,p,hj,hl,hp,hcode⟩
      exact (hb z).mpr ⟨child,t,(ForcingLabelSet.edge_labelSet hM hs child t).mpr ⟨rfl,j,hj,hl⟩,p,hp,hcode⟩
  · intro hb z
    constructor
    · intro hz
      obtain ⟨child,j,p,hj,hl,hp,hcode⟩ := (hb z).mp hz
      exact ⟨child,t,(ForcingLabelSet.edge_labelSet hM hs child t).mpr ⟨rfl,j,hj,hl⟩,p,hp,hcode⟩
    · rintro ⟨child,d,he,p,hp,hcode⟩
      obtain ⟨_,j,hj,hl⟩ := (ForcingLabelSet.edge_labelSet hM hs child d).mp he
      exact (hb z).mpr ⟨child,j,p,hj,hl,hp,hcode⟩

theorem edge_bound (hM : FirstOrder.Theory.Models M nativeZF)
    {W I K c t b B : M.Carrier .set} (hb : LabelBound W I K c t b B) (child p : M.Carrier .set) :
    PureKuratowski.PairMember M child p B ↔ (Project.FirstOrderSemantics.reduct M).mem p W ∧
      ∃ j, (Project.FirstOrderSemantics.reduct M).mem j I ∧ Label W K c t j b child := by
  constructor
  · rintro ⟨z,hcode,hz⟩
    obtain ⟨x,j,q,hj,hl,hq,hcode'⟩ := (hb z).mp hz
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hcode hcode'
    exact ⟨hq,j,hj,hl⟩
  · rintro ⟨hp,j,hj,hl⟩
    obtain ⟨z,hcode⟩ := KuratowskiZF.exists_code hM child p
    exact ⟨z,hcode,(hb z).mpr ⟨child,j,p,hj,hl,hp,hcode⟩⟩

/-- Source normalized_subset_labelSet, for every raw subset of the actual bound.
The stronger statement does not need an extra HS or rank hypothesis. -/
theorem normalized_subset (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (R : Formula (k+2)) (H : Formula (k+1)) (env : Fin k → M.Carrier .set)
    {W I K c t b sigma B nu p : M.Carrier .set}
    (hs : LabelSet W I K c t b sigma) (hb : LabelBound W I K c t b B) (hnu : Subset nu B)
    (ht : (Project.FirstOrderSemantics.reduct M).mem t W)
    (hTop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → MapRel R env q t) :
    SubsetF R H env W p nu sigma := by
  intro tau _ q hq _ hm
  apply (ForcingAtomicRelations.mem_iff hM R env W tau sigma q).mpr
  refine ⟨hq,?_⟩
  intro r hr hrq
  obtain ⟨s,child,d,hsW,hsr,_,he,_,heq⟩ :=
    ((ForcingAtomicRelations.mem_iff hM R env W tau nu q).mp hm).2 r hr hrq
  have heB : PureKuratowski.PairMember M child d B := by
    obtain ⟨z,hcode,hz⟩ := he
    exact ⟨z,hcode,hnu z hz⟩
  obtain ⟨_,j,hj,hl⟩ := (edge_bound hM hb child d).mp heB
  exact ⟨s,child,t,hsW,hsr,ht,(ForcingLabelSet.edge_labelSet hM hs child t).mpr ⟨rfl,j,hj,hl⟩,
    hTop s hsW,heq⟩

end PPAC.Migration.ForcingLabelBound
