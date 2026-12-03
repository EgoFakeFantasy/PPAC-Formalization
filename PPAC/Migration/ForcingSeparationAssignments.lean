import YesMetaZFC.SetTheory.Definitional.Project
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Assignment

namespace PPAC.Migration.ForcingSeparationAssignments
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The selection test binds the candidate pair, its condition, then its
child. All other slots come from the same base assignment. -/
def placed (base pairSlot conditionSlot childSlot pair result : M.Domain) : Prop :=
  ∃ child condition first second, I.Codes pair child condition ∧
    Senv_update_d I base pairSlot pair first ∧ Senv_update_d I first conditionSlot condition second ∧
    Senv_update_d I second childSlot child result

private def four {n} (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ

def placementBody {𝒞 : OrderedPairConvention} {n} (E base iz ip ic z f : Fin n) : Formula 1 n :=
  let steps : Formula 1 (n+4) := .conj (𝒞.code (.bound (four z)) (.bound 3) (.bound 2))
    (.conj (senv_update_m (𝒞 := 𝒞) (.bound (four base)) (.bound (four iz)) (.bound (four z)) (.bound 1))
      (.conj (senv_update_m (𝒞 := 𝒞) (.bound 1) (.bound (four ip)) (.bound 2) .newest)
        (senv_update_m (𝒞 := 𝒞) .newest (.bound (four ic)) (.bound 3) (.bound (four f)))))
  .conj (.mem (.bound f) (.bound E)) (.existsE (.existsE (.existsE (.existsE steps))))

private theorem placement_closed {n} (E base iz ip ic z f : Fin n) :
    (placementBody (𝒞 := 𝒞) E base iz ip ic z f).FreeClosed := by
  simp -implicitDefEqProofs [placementBody, Definitional.Formula.FreeClosed]

theorem placement_body_at (hE : SetTheory.Extensional M) {n} (env : SetTheory.Env M n) (e b iz ip ic z f : Fin n) :
    Formula.satisfies env (placementBody (𝒞 := 𝒞) e b iz ip ic z f) ↔
      M.mem (env.bound f) (env.bound e) ∧
        placed I (env.bound b) (env.bound iz) (env.bound ip) (env.bound ic) (env.bound z) (env.bound f) := by
  simp only [placementBody, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff, I.satisfies_code_iff, senv_update_sat_l I hE,
    Term.eval_bound, Definitional.Term.eval_newest, placed]
  rfl

def placement {𝒞 : OrderedPairConvention} : BinarySchema 5 where
  body := placementBody (𝒞 := 𝒞) 6 2 3 4 5 1 0
  freeClosed := placement_closed _ _ _ _ _ _ _

theorem placement_at (hE : SetTheory.Extensional M) (env : SetTheory.Env M 5) (z f : M.Domain) :
    (placement (𝒞 := 𝒞)).denote env z f ↔ M.mem f (env.bound 4) ∧
      placed I (env.bound 0) (env.bound 1) (env.bound 2) (env.bound 3) z f :=
  placement_body_at I hE ((env.push z).push f) 6 2 3 4 5 1 0

private theorem placed_unique (hE : SetTheory.Extensional M) {base iz ip ic pair f g : M.Domain}
    (left : placed I base iz ip ic pair f) (right : placed I base iz ip ic pair g) : f = g := by
  obtain ⟨x, p, a, b, zp, aa, bb, ff⟩ := left
  obtain ⟨x', p', a', b', zp', aa', bb', gg⟩ := right
  obtain ⟨rfl, rfl⟩ := I.injective zp zp'
  obtain rfl := senv_update_unique_l I hE aa aa'
  obtain rfl := senv_update_unique_l I hE bb bb'
  exact senv_update_unique_l I hE ff gg

/-- Changing the assignment space preserves the original graph on the
same candidate product with the same base and placement slots. -/
theorem graph_eq_of_placement (hE : SetTheory.Extensional M) {X E D base iz ip ic G H : M.Domain}
    (left : M.IsSetFunctionFromTo I G X E) (right : M.IsSetFunctionFromTo I H X D)
    (placedG : ∀ z f, M.PairMember I z f G → placed I base iz ip ic z f)
    (placedH : ∀ z f, M.PairMember I z f H → placed I base iz ip ic z f) : G = H := by
  apply left.1.1.eq_of_pairMember_iff hE right.1.1
  intro z f
  constructor
  · intro edge
    obtain ⟨g, _, other⟩ := right.2.2 z (left.input_mem_of_pairMember edge)
    exact (placed_unique I hE (placedG z f edge) (placedH z g other)).symm ▸ other
  · intro edge
    obtain ⟨g, _, other⟩ := left.2.2 z (right.input_mem_of_pairMember edge)
    exact (placed_unique I hE (placedH z f edge) (placedG z g other)).symm ▸ other

/-- A single graph for every candidate on X. Its values are the exact
three updates of one parameter assignment, including when X is empty. -/
theorem graph_exists (zf : M.Models ZF) {X U w E base iz ip ic : M.Domain}
    (space : M.IsFunctionSpace I E w U) (initial : M.mem base E)
    (indices : M.mem iz w ∧ M.mem ip w ∧ M.mem ic w)
    (geometry : ∀ z, M.mem z X → M.mem z U ∧ ∃ x p, I.Codes z x p ∧ M.mem x U ∧ M.mem p U) :
    ∃ G, M.IsSetFunctionFromTo I G X E ∧ ∀ z f, M.PairMember I z f G ↔
      M.mem z X ∧ (M.mem f E ∧ placed I base iz ip ic z f) := by
  let env : SetTheory.Env M 5 := {
    free := fun _ => base
    bound := Fin.cases base (Fin.cases iz (Fin.cases ip (Fin.cases ic (fun _ => E)))) }
  let schema := placement (𝒞 := 𝒞)
  have point (z f : M.Domain) : schema.denote env z f ↔ M.mem f E ∧ placed I base iz ip ic z f :=
    placement_at I zf.1 env z f
  have total (z : M.Domain) (hz : M.mem z X) : ∃ f, schema.denote env z f := by
    obtain ⟨hzU, x, p, pair, hx, hp⟩ := geometry z hz
    obtain ⟨first, h₁, f₁⟩ := senv_update_exists_l I zf ((space base).mp initial) indices.1 hzU
    obtain ⟨second, h₂, f₂⟩ := senv_update_exists_l I zf f₁ indices.2.1 hp
    obtain ⟨last, h₃, f₃⟩ := senv_update_exists_l I zf f₂ indices.2.2 hx
    exact ⟨last, (point z _).mpr ⟨(space last).mpr f₃, x, p, first, second, pair, h₁, h₂, h₃⟩⟩
  have unique (z f g : M.Domain) (hf : schema.denote env z f) (hg : schema.denote env z g) : f = g :=
    placed_unique I zf.1 ((point z f).mp hf).2 ((point z g).mp hg).2
  obtain ⟨G, fn, atPair⟩ := ZF.exists_setFunctionFromTo_of_denote zf I schema env total
    (fun z _ f g hf hg => unique z f g hf hg) (fun z f _ hf => ((point z f).mp hf).1)
  exact ⟨G, fn, fun z f => (atPair z f).trans (and_congr_right fun _ => point z f)⟩

/-- The original inputs to the graph construction, before binding the graph. -/
def graphInputs {𝒞 : OrderedPairConvention} : Formula 1 8 :=
  .conj (Formula.isFunctionSpace 𝒞 (.bound 4) (.bound 5) (.bound 6))
    (.conj (.mem (.bound 3) (.bound 4)) (.conj (.mem (.bound 2) (.bound 5))
      (.conj (.mem (.bound 1) (.bound 5)) (.mem .newest (.bound 5)))))

theorem graph_inputs_closed : (graphInputs (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphInputs, Definitional.Formula.FreeClosed, Formula.isFunctionSpace]

/-- The original graph and its exact placement equation. -/
def graphOutput {𝒞 : OrderedPairConvention} : Formula 1 9 :=
  let atPair : Formula 1 11 := .iff (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (.conj (.mem (.bound 1) (.bound 10)) (placementBody (𝒞 := 𝒞) 7 6 5 4 3 1 0))
  .conj (Formula.isFunctionFromTo 𝒞 .newest (.bound 8) (.bound 5)) (.forallE (.forallE atPair))

theorem graph_output_closed : (graphOutput (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphOutput, Definitional.Formula.FreeClosed, placement_closed,
    Formula.isFunctionFromTo, Formula.orderedPairMem]

/-- Free bound slots are the domain U and the product X. The caller
supplies the assignment space, the actual parameter assignment and the
three slot numbers once for the entire product. -/
def graphLaw {𝒞 : OrderedPairConvention} : Formula 1 2 :=
  let row : Formula 1 8 := .imp (graphInputs (𝒞 := 𝒞)) (.existsE (graphOutput (𝒞 := 𝒞)))
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE row)))))

theorem graph_law_closed : (graphLaw (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [graphLaw, Definitional.Formula.FreeClosed, graph_inputs_closed, graph_output_closed]

theorem graph_law_at (zf : M.Models ZF) (env : SetTheory.Env M 2)
    (pairs : ∀ z, M.mem z (env.bound 1) → M.mem z (env.bound 0) ∧
      ∃ x p, I.Codes z x p ∧ M.mem x (env.bound 0) ∧ M.mem p (env.bound 0)) :
    Formula.satisfies env (graphLaw (𝒞 := 𝒞)) := by
  simp only [graphLaw, graphInputs, graphOutput, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_isFunctionSpace_iff I zf.1, Formula.satisfies_isFunctionFromTo_iff I zf.1,
    Formula.satisfies_orderedPairMem_iff I, placement_body_at I zf.1,
    Term.eval_bound, Definitional.Term.eval_newest]
  intro w E base iz ip ic initial
  exact graph_exists I zf initial.1 initial.2.1 initial.2.2 pairs

end PPAC.Migration.ForcingSeparationAssignments
