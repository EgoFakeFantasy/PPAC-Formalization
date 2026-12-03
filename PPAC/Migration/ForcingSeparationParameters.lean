import PPAC.Migration.ForcingSeparationAssignments

namespace PPAC.Migration.ForcingSeparationParameters
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Keep each value in the original internal tuple and use X outside its
domain. X is already an element of the layer U, even for an empty tuple. -/
private def parameterValue {𝒞 : OrderedPairConvention} : BinarySchema 3 where
  body := .disj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq .newest (.bound 4)))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, Formula.orderedPairMem, Formula.extensionalEq]

theorem extend_tuple (zf : M.Models ZF) {X U w n tuple : M.Domain}
    (hX : M.mem X U) (fn : M.IsSetFunctionFromTo I tuple n U) :
    ∃ f, M.IsSetFunctionFromTo I f w U ∧ ∀ i y, M.mem i w →
      (M.PairMember I i y f ↔ M.PairMember I i y tuple ∨ (¬M.mem i n ∧ y = X)) := by
  let env : SetTheory.Env M 3 := { free := fun _ => X, bound := Fin.cases tuple (Fin.cases n (fun _ => X)) }
  let rule := parameterValue (𝒞 := 𝒞)
  have atValue (i y : M.Domain) : rule.denote env i y ↔ M.PairMember I i y tuple ∨ (¬M.mem i n ∧ y = X) := by
    simp only [rule, parameterValue, BinarySchema.denote, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
      Formula.satisfies_extensionalEq_iff_eq zf.1, Term.eval_bound, Definitional.Term.eval_newest]
    rfl
  have total (i : M.Domain) (_ : M.mem i w) : ∃ y, rule.denote env i y := by
    by_cases hi : M.mem i n
    · obtain ⟨y, _, hy⟩ := fn.2.2 i hi
      exact ⟨y, (atValue i y).mpr (.inl hy)⟩
    · exact ⟨X, (atValue i X).mpr (.inr ⟨hi, rfl⟩)⟩
  have unique (i y v : M.Domain) (hy : rule.denote env i y) (hv : rule.denote env i v) : y = v := by
    by_cases hi : M.mem i n
    · exact fn.1.2 i y v (((atValue i y).mp hy).resolve_right (fun h => h.1 hi))
        (((atValue i v).mp hv).resolve_right (fun h => h.1 hi))
    · have eqDefault (x : M.Domain) (h : rule.denote env i x) : x = X :=
        (((atValue i x).mp h).resolve_left (fun hit => hi (fn.input_mem_of_pairMember hit))).2
      exact (eqDefault y hy).trans (eqDefault v hv).symm
  obtain ⟨f, valid, edges⟩ := ZF.exists_setFunctionFromTo_of_denote zf I rule env total
    (fun i _ y v hy hv => unique i y v hy hv) (fun i y _ hy => ((atValue i y).mp hy).elim
      (fun h => fn.output_mem_of_pairMember h) (fun h => h.2.symm ▸ hX))
  exact ⟨f, valid, fun i y hi => ((edges i y).trans (and_iff_right hi)).trans (atValue i y)⟩

/-- Inputs are the parameter graph on n, its internally finite length,
and omega. Return the entire assignment space, an extension of the actual
tuple, and the successive slots for the condition and the child. -/
def law {𝒞 : OrderedPairConvention} : Formula 1 2 :=
  -- original slots U, X; after the universal binders: tuple, n, w, U, X
  let given : Formula 1 5 := .conj (Formula.isOmega (.bound 2)) (.conj (.mem (.bound 1) (.bound 2))
    (Formula.isFunctionFromTo 𝒞 .newest (.bound 1) (.bound 3)))
  -- after E, base, ip, ic: ic, ip, base, E, tuple, n, w, U, X
  let keep : Formula 1 9 := .forallE (.forallE (.imp (.mem (.bound 1) (.bound 7))
    (.iff (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4))
          (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 6)))))
  let result : Formula 1 9 := .conj (Formula.isFunctionSpace 𝒞 (.bound 3) (.bound 6) (.bound 7))
    (.conj (.mem (.bound 2) (.bound 3)) (.conj (Formula.isSuccessor (.bound 1) (.bound 5))
    (.conj (Formula.isSuccessor .newest (.bound 1)) (.conj (.mem (.bound 1) (.bound 6))
    (.conj (.mem .newest (.bound 6)) keep)))))
  .forallE (.forallE (.forallE (.imp given (.existsE (.existsE (.existsE (.existsE result)))))))

theorem law_closed : (law (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [law, Definitional.Formula.FreeClosed, Formula.isOmega, Formula.isSuccessor,
    Formula.isFunctionSpace, Formula.isFunctionFromTo, Formula.orderedPairMem]

include I in
theorem law_at (zf : M.Models ZF) (env : SetTheory.Env M 2) (hX : M.mem (env.bound 1) (env.bound 0)) :
    Formula.satisfies env (law (𝒞 := 𝒞)) := by
  simp only [law, Formula.satisfies_forall_iff, Formula.satisfies_exists_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_isOmega_iff,
    Formula.satisfies_isSuccessor_iff, Formula.satisfies_isFunctionSpace_iff I zf.1,
    Formula.satisfies_isFunctionFromTo_iff I zf.1, Formula.satisfies_orderedPairMem_iff I,
    Term.eval_bound, Definitional.Term.eval_newest]
  intro w n tuple h
  obtain ⟨ip, sp, hp⟩ := h.1.1.2 n h.2.1
  obtain ⟨ic, sc, hc⟩ := h.1.1.2 ip hp
  obtain ⟨E, space⟩ := ZF.exists_functionSpace zf I w (env.bound 0)
  obtain ⟨base, fn, edges⟩ := extend_tuple I zf (w := w) hX h.2.2
  refine ⟨E, base, ip, ic, space, (space base).mpr fn, sp, sc, hp, hc, ?_⟩
  intro i x hi
  exact (edges i x (h.1.transitive zf n h.2.1 i hi)).trans
    ⟨fun hit => hit.resolve_right (fun off => off.1 hi), Or.inl⟩

end PPAC.Migration.ForcingSeparationParameters
