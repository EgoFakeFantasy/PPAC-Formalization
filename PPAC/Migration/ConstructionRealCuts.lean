/- Internal rounded lower cuts of the accepted fraction preorder.
Representation adapter for pinned DiagramOrder.HeightCost and MonoidBase.missedSup.
Only the nonnegative order/completeness interface is claimed here; field arithmetic
and the source margin are separate obligations. Reuses native Separation/PowerSet/Union. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionFractionDensity

namespace PPAC.Migration.ConstructionRealCuts
ppac_model M in_universe u
open ConstructionFractionOrder ConstructionFractionDensity
set_option maxRecDepth 8192

abbrev Subset (a b : M.Carrier .set) : Prop :=
  ∀ p, (Project.FirstOrderSemantics.reduct M).mem p a → (Project.FirstOrderSemantics.reduct M).mem p b

/-- Empty cuts are allowed (zero); the whole fraction carrier is excluded. -/
def Cut (hM : FirstOrder.Theory.Models M nativeZF) (w Q c : M.Carrier .set) : Prop :=
  Subset c Q ∧
  (∀ p q, (Project.FirstOrderSemantics.reduct M).mem q c → Le hM w p q →
    (Project.FirstOrderSemantics.reduct M).mem p c) ∧
  (∀ p, (Project.FirstOrderSemantics.reduct M).mem p c → ∃ q,
    (Project.FirstOrderSemantics.reduct M).mem q c ∧ Lt hM w p q) ∧
  (∃ q, (Project.FirstOrderSemantics.reduct M).mem q Q ∧ ¬ (Project.FirstOrderSemantics.reduct M).mem q c)

def cut {m : Nat} (w Q c : Fin m) : Project.Formula 1 m :=
  .conj (Project.Formula.subset (.bound c) (.bound Q))
    (.conj (.forallE (.forallE (.imp (.mem (.bound 0) (.bound c.succ.succ))
      (.imp (le w.succ.succ 1 0) (.mem (.bound 1) (.bound c.succ.succ))))))
      (.conj (.forallE (.imp (.mem (.bound 0) (.bound c.succ)) (.existsE
        (.conj (.mem (.bound 0) (.bound c.succ.succ)) (lt w.succ.succ 1 0)))))
        (.existsE (.conj (.mem (.bound 0) (.bound Q.succ)) (.neg (.mem (.bound 0) (.bound c.succ)))))))

interpret_project_formula cut {m} (w Q c) ↔ Cut hM
  closed_with [le_freeClosed, lt_freeClosed]
  interpreted_with [Subset, Project.Formula.satisfies_subset_iff, le_semantics hM, lt_semantics hM]

def Principal (hM : FirstOrder.Theory.Models M nativeZF) (w Q q c : M.Carrier .set) : Prop :=
  ∀ p, (Project.FirstOrderSemantics.reduct M).mem p c ↔
    (Project.FirstOrderSemantics.reduct M).mem p Q ∧ Lt hM w p q

def principal {m : Nat} (w Q q c : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound c.succ))
    (.conj (.mem (.bound 0) (.bound Q.succ)) (lt w.succ 0 q.succ)))

interpret_project_formula principal {m} (w Q q c) ↔ Principal hM
  closed_with [lt_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, lt_semantics hM]

theorem exists_principal (hM : FirstOrder.Theory.Models M nativeZF) (w Q q : M.Carrier .set) :
    ∃ c, Principal hM w Q q c := by
  let schema : Project.UnarySchema 2 := { body := lt 1 0 2, freeClosed := lt_freeClosed _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := Fin.cases w (fun _ => q), free := fun _ => w }
  obtain ⟨c,hc⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env Q
  refine ⟨c,fun p => ?_⟩
  exact (hc p).trans (and_congr_right (fun _ => lt_semantics hM (env.push p) 1 0 2))

theorem principal_unique (hM : FirstOrder.Theory.Models M nativeZF) {w Q q c d : M.Carrier .set}
    (hc : Principal hM w Q q c) (hd : Principal hM w Q q d) : c = d :=
  (ModelTransfer.extensionality hM).eq_of_same_members c d (fun p => (hc p).trans (hd p).symm)

theorem principal_cut (hM : FirstOrder.Theory.Models M nativeZF) {w Q q c : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q Q) (hc : Principal hM w Q q c) : Cut hM w Q c := by
  refine ⟨fun p hp => ((hc p).mp hp).1,?_,?_,q,hq,?_⟩
  · intro p r hr hpr
    have hprCopy := hpr
    obtain ⟨a,b,d,e,hp,_,_⟩ := hprCopy
    exact (hc p).mpr ⟨(hQ p).mpr ⟨a,b,hp⟩,le_lt_trans hM hw hpr ((hc r).mp hr).2⟩
  · intro p hp
    obtain ⟨r,hr,hpr,hrq⟩ := dense hM hw ((hc p).mp hp).2
    exact ⟨r,(hc r).mpr ⟨(hQ r).mpr hr,hrq⟩,hpr⟩
  · exact fun h => lt_irrefl ((hc q).mp h).2

/-- Principal cuts compare by the original numerical preorder, not code equality. -/
theorem principal_subset_iff (hM : FirstOrder.Theory.Models M nativeZF) {w Q q r c d : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q Q) (hr : (Project.FirstOrderSemantics.reduct M).mem r Q)
    (hc : Principal hM w Q q c) (hd : Principal hM w Q r d) : Subset c d ↔ Le hM w q r := by
  constructor
  · intro hsub
    classical
    by_cases hqr : Le hM w q r
    · exact hqr
    · have hrq := (le_total hM hw ((hQ q).mp hq) ((hQ r).mp hr)).resolve_left hqr
      have hrc := (hc r).mpr ⟨hr,hrq,hqr⟩
      exact (lt_irrefl ((hd r).mp (hsub r hrc)).2).elim
  · intro hqr p hp
    obtain ⟨hpQ,hpq⟩ := (hc p).mp hp
    exact (hd p).mpr ⟨hpQ,lt_le_trans hM hw hpq hqr⟩

theorem principal_eq_iff (hM : FirstOrder.Theory.Models M nativeZF) {w Q q r c d : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q Q) (hr : (Project.FirstOrderSemantics.reduct M).mem r Q)
    (hc : Principal hM w Q q c) (hd : Principal hM w Q r d) : c = d ↔ Le hM w q r ∧ Le hM w r q := by
  constructor
  · intro he
    exact ⟨(principal_subset_iff hM hw hQ hq hr hc hd).mp (fun _ h => he ▸ h),
      (principal_subset_iff hM hw hQ hr hq hd hc).mp (fun _ h => he.symm ▸ h)⟩
  · rintro ⟨hqr,hrq⟩
    exact (ModelTransfer.extensionality hM).eq_of_same_members c d (fun p =>
      ⟨(principal_subset_iff hM hw hQ hq hr hc hd).mpr hqr p,
        (principal_subset_iff hM hw hQ hr hq hd hc).mpr hrq p⟩)

def CutCarrier (hM : FirstOrder.Theory.Models M nativeZF) (w Q R : M.Carrier .set) : Prop :=
  ∀ c, (Project.FirstOrderSemantics.reduct M).mem c R ↔ Cut hM w Q c

def cutCarrier {m : Nat} (w Q R : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound R.succ)) (cut w.succ Q.succ 0))

interpret_project_formula cutCarrier {m} (w Q R) ↔ CutCarrier hM
  closed_with [cut_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, cut_semantics hM]

theorem exists_cutCarrier (hM : FirstOrder.Theory.Models M nativeZF) (w Q : M.Carrier .set) :
    ∃ R, CutCarrier hM w Q R := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨power,hpower⟩ := ZF.exists_powerSet hZF Q
  let schema : Project.UnarySchema 2 := { body := cut 1 2 0, freeClosed := cut_freeClosed _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := Fin.cases w (fun _ => Q), free := fun _ => w }
  obtain ⟨R,hR⟩ := ZF.separation_exists_d hZF schema env power
  have he : ∀ c, Project.Formula.satisfies (env.push c) schema.body ↔ Cut hM w Q c :=
    fun c => cut_semantics hM (env.push c) 1 2 0
  exact ⟨R,fun c => ⟨fun h => (he c).mp ((hR c).mp h).2,
    fun h => (hR c).mpr ⟨(hpower c).mpr h.1,(he c).mpr h⟩⟩⟩

theorem cuts_total (hM : FirstOrder.Theory.Models M nativeZF) {w Q c d : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (hc : Cut hM w Q c) (hd : Cut hM w Q d) : Subset c d ∨ Subset d c := by
  classical
  by_cases h : Subset c d
  · exact Or.inl h
  · right
    obtain ⟨p,hp⟩ := Classical.not_forall.mp h
    have hpc : (Project.FirstOrderSemantics.reduct M).mem p c := Classical.byContradiction (fun hn => hp (fun h => (hn h).elim))
    have hpd : ¬ (Project.FirstOrderSemantics.reduct M).mem p d := fun hd => hp (fun _ => hd)
    intro q hqd
    rcases le_total hM hw ((hQ q).mp (hd.1 q hqd)) ((hQ p).mp (hc.1 p hpc)) with hqp | hpq
    · exact hc.2.1 q p hpc hqp
    · exact (hpd (hd.2.1 p q hqd hpq)).elim

/-- An internal union gives the least upper bound of every internally bounded
set of cuts. No enumeration, external standardness or choice function occurs. -/
theorem bounded_union (hM : FirstOrder.Theory.Models M nativeZF) {w Q R family upper : M.Carrier .set}
    (hR : CutCarrier hM w Q R) (hf : Subset family R) (hu : Cut hM w Q upper)
    (hbound : ∀ c, (Project.FirstOrderSemantics.reduct M).mem c family → Subset c upper) :
    ∃ s, Cut hM w Q s ∧
      (∀ c, (Project.FirstOrderSemantics.reduct M).mem c family → Subset c s) ∧
      (∀ t, (∀ c, (Project.FirstOrderSemantics.reduct M).mem c family → Subset c t) → Subset s t) := by
  obtain ⟨s,hs⟩ := KP.exists_union (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) family
  have hc : ∀ c, (Project.FirstOrderSemantics.reduct M).mem c family → Cut hM w Q c :=
    fun c hc => (hR c).mp (hf c hc)
  refine ⟨s,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨c,hcf,hpc⟩ := (hs p).mp hp
    exact (hc c hcf).1 p hpc
  · intro p q hqs hpq
    obtain ⟨c,hcf,hqc⟩ := (hs q).mp hqs
    exact (hs p).mpr ⟨c,hcf,(hc c hcf).2.1 p q hqc hpq⟩
  · intro p hp
    obtain ⟨c,hcf,hpc⟩ := (hs p).mp hp
    obtain ⟨q,hqc,hpq⟩ := (hc c hcf).2.2.1 p hpc
    exact ⟨q,(hs q).mpr ⟨c,hcf,hqc⟩,hpq⟩
  · obtain ⟨q,hq,hnq⟩ := hu.2.2.2
    refine ⟨q,hq,fun hqs => ?_⟩
    obtain ⟨c,hcf,hqc⟩ := (hs q).mp hqs
    exact hnq (hbound c hcf q hqc)
  · exact fun c hcf p hpc => (hs p).mpr ⟨c,hcf,hpc⟩
  · intro t ht p hp
    obtain ⟨c,hcf,hpc⟩ := (hs p).mp hp
    exact ht c hcf p hpc

def UpperBound (family upper : M.Carrier .set) : Prop :=
  ∀ c, (Project.FirstOrderSemantics.reduct M).mem c family → Subset c upper

def upperBound {m : Nat} (family upper : Fin m) : Project.Formula 1 m :=
  .forallE (.imp (.mem (.bound 0) (.bound family.succ))
    (Project.Formula.subset (.bound 0) (.bound upper.succ)))

theorem upperBound_freeClosed {m : Nat} (family upper : Fin m) : (upperBound family upper).FreeClosed := by
  simp -implicitDefEqProofs [upperBound,Definitional.Formula.FreeClosed]

theorem upperBound_semantics {m : Nat} (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m)
    (family upper : Fin m) : Project.Formula.satisfies env (upperBound family upper) ↔
      UpperBound (env.bound family) (env.bound upper) := by
  simp only [upperBound,UpperBound,Subset,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_subset_iff,Project.Term.eval_bound]
  rfl

def supremum {m : Nat} (family s : Fin m) : Project.Formula 1 m :=
  .conj (upperBound family s) (.forallE (.imp (upperBound family.succ 0)
    (Project.Formula.subset (.bound s.succ) (.bound 0))))

theorem supremum_freeClosed {m : Nat} (family s : Fin m) : (supremum family s).FreeClosed := by
  simp -implicitDefEqProofs [supremum,Definitional.Formula.FreeClosed,upperBound_freeClosed]

theorem supremum_semantics {m : Nat} (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m)
    (family s : Fin m) : Project.Formula.satisfies env (supremum family s) ↔
      UpperBound (env.bound family) (env.bound s) ∧
        ∀ t, UpperBound (env.bound family) t → Subset (env.bound s) t := by
  simp only [supremum,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_subset_iff,upperBound_semantics,
    Project.Term.eval_bound,Subset]
  rfl

def embedding {m : Nat} (w Q R : Fin m) : Project.Formula 1 m :=
  .forallE (.imp (.mem (.bound 0) (.bound Q.succ)) (.existsE
    (.conj (.mem (.bound 0) (.bound R.succ.succ)) (principal w.succ.succ Q.succ.succ 1 0))))

end PPAC.Migration.ConstructionRealCuts
