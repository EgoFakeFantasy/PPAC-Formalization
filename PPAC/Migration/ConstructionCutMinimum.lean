/- Literal minimum for the pinned rawCost recursion. Reuse the accepted
comparison of all internal cuts; no additional real-field construction. -/
import PPAC.Migration.ConstructionCutArithmetic

namespace PPAC.Migration.ConstructionCutMinimum
ppac_model M in_universe u
open ConstructionFractionOrder ConstructionRealCuts
set_option maxRecDepth 8192

def Value (a b c : M.Carrier .set) : Prop := ∀ p,
  (Project.FirstOrderSemantics.reduct M).mem p c ↔
    (Project.FirstOrderSemantics.reduct M).mem p a ∧ (Project.FirstOrderSemantics.reduct M).mem p b

def value {m : Nat} (a b c : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound c.succ))
    (.conj (.mem (.bound 0) (.bound a.succ)) (.mem (.bound 0) (.bound b.succ))))

theorem value_freeClosed {m : Nat} (a b c : Fin m) : (value a b c).FreeClosed := by
  simp -implicitDefEqProofs [value,Definitional.Formula.FreeClosed]

theorem value_semantics {m : Nat} (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m)
    (a b c : Fin m) : Project.Formula.satisfies env (value a b c) ↔
      Value (env.bound a) (env.bound b) (env.bound c) := by
  simp only [value,Value,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_conj_iff,Project.Term.eval_bound]
  rfl

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF) {a b c d : M.Carrier .set}
    (hc : Value a b c) (hd : Value a b d) : c = d :=
  (ModelTransfer.extensionality hM).eq_of_same_members c d (fun p => (hc p).trans (hd p).symm)

theorem exists_minimum (hM : FirstOrder.Theory.Models M nativeZF) {w Q a b : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (ha : Cut hM w Q a) (hb : Cut hM w Q b) : ∃ c, Cut hM w Q c ∧ Value a b c := by
  rcases cuts_total hM hw hQ ha hb with hab | hba
  · exact ⟨a,ha,fun p => ⟨fun hp => ⟨hp,hab p hp⟩,And.left⟩⟩
  · exact ⟨b,hb,fun p => ⟨fun hp => ⟨hba p hp,hp⟩,And.right⟩⟩

theorem value_cases (hM : FirstOrder.Theory.Models M nativeZF) {w Q a b c : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (ha : Cut hM w Q a) (hb : Cut hM w Q b) (hc : Value a b c) : c = a ∨ c = b := by
  rcases cuts_total hM hw hQ ha hb with hab | hba
  · exact Or.inl (value_unique hM hc (fun p => ⟨fun hp => ⟨hp,hab p hp⟩,And.left⟩))
  · exact Or.inr (value_unique hM hc (fun p => ⟨fun hp => ⟨hba p hp,hp⟩,And.right⟩))

theorem value_bounds {a b c : M.Carrier .set} (hc : Value a b c) : Subset c a ∧ Subset c b :=
  ⟨fun p hp => ((hc p).mp hp).1,fun p hp => ((hc p).mp hp).2⟩

theorem value_nonempty (hM : FirstOrder.Theory.Models M nativeZF) {w Q a b c : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (ha : Cut hM w Q a) (hb : Cut hM w Q b) (hc : Value a b c)
    (han : ∃ p, (Project.FirstOrderSemantics.reduct M).mem p a)
    (hbn : ∃ p, (Project.FirstOrderSemantics.reduct M).mem p b) :
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p c := by
  rcases value_cases hM hw hQ ha hb hc with rfl | rfl
  · exact han
  · exact hbn

end PPAC.Migration.ConstructionCutMinimum
