import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Builder
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Satisfaction

namespace PPAC.Migration.ForcingSeparationBinders
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The new root of the program is precisely the first position after its
input program. The instruction at that root reads the specified slot and
jumps to the supplied body root, also for internally nonstandard programs. -/
private theorem append_exists (zf : M.Models ZF) {U R c w i a n F k : M.Domain}
    (model : Smdl_d I c U R) (omegaSet : M.IsOmega w) (slot : M.mem i w)
    (body : Sformula_d I w a n F k) :
    ∃ b m G op, Sformula_d I w b m G n ∧ M.PairMember I n op G ∧ Sop_d I 3 op i k ∧
      (∀ t v, M.mem t n → (M.PairMember I t v G ↔ M.PairMember I t v F)) ∧
      ∀ f, M.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c b f ↔ ∃ x g, M.mem x U ∧ Senv_update_d I f i x g ∧ Satisfies_d I w c a g) := by
  obtain ⟨op, hop⟩ := sop_exists_l I (ZF.modelsKP zf) 3 i k
  obtain ⟨m, G, built, edge⟩ := sfm_node_build_l I zf omegaSet body.2.1
    (Or.inr (Or.inr (Or.inr ⟨i, k, hop, slot, body.2.2⟩)))
  obtain ⟨b, code⟩ := I.total G n
  have parent : Sformula_d I w b m G n := ⟨code, built.program, built.root⟩
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  obtain ⟨H, table⟩ := seval_exists_l I zf U R E G built.program.2.1.1
  refine ⟨b, m, G, op, parent, edge, hop, ?_, ?_⟩
  · intro t v ht
    exact ⟨fun h => (built.cut.2 t v).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t v).mp h).2⟩
  · intro f hf
    refine (satisfies_decode_l I zf.1 model parent space).trans
      ((ssat_exists_l I zf built.program table edge hop ((space f).mpr hf)).trans ?_)
    exact exists_congr fun x => exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
      (built.sat_l I zf body.2.1 body.2.2 U R E g).symm.trans
        (satisfies_decode_l I zf.1 model body space).symm

/-- Bound slots of the ambient model-data tuple are R, c, U. The source
compiler may instantiate this same clause at successive binder positions. -/
def law {𝒞 : OrderedPairConvention} : Formula 1 3 :=
  let initial : Formula 1 9 := .conj (Formula.isOmega (.bound 5)) (.conj (.mem (.bound 4) (.bound 5))
    (sformula_m (𝒞 := 𝒞) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest))
  -- After four witnesses the slots are op, G, m, b, k, F, n, a, i, w, R, c, U.
  let valid : Formula 1 13 := sformula_m (𝒞 := 𝒞) (.bound 9) (.bound 3) (.bound 2) (.bound 1) (.bound 6)
  let edge : Formula 1 13 := Formula.orderedPairMem 𝒞 (.bound 6) .newest (.bound 1)
  let opcode : Formula 1 13 := sop_m (𝒞 := 𝒞) 3 .newest (.bound 8) (.bound 4)
  let oldRows : Formula 1 13 := .forallE (.forallE (.imp (.mem (.bound 1) (.bound 8))
    (.iff (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
          (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 7)))))
  let child : Formula 1 16 := .conj (.mem (.bound 1) (.bound 15))
    (.conj (senv_update_m (𝒞 := 𝒞) (.bound 2) (.bound 11) (.bound 1) .newest)
      (satisfies_m (𝒞 := 𝒞) (.bound 12) (.bound 14) (.bound 10) .newest))
  let truth : Formula 1 13 := .forallE (.imp (Formula.isFunctionFromTo 𝒞 .newest (.bound 10) (.bound 13))
    (.iff (satisfies_m (𝒞 := 𝒞) (.bound 10) (.bound 12) (.bound 4) .newest) (.existsE (.existsE child))))
  let found : Formula 1 9 := .existsE (.existsE (.existsE (.existsE
    (.conj valid (.conj edge (.conj opcode (.conj oldRows truth)))))))
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp initial found))))))

theorem law_closed : (law (𝒞 := 𝒞)).FreeClosed := by
  simp -implicitDefEqProofs [law, Definitional.Formula.FreeClosed, Formula.isFunctionFromTo, Formula.orderedPairMem,
    Formula.isOmega]

theorem law_at (zf : M.Models ZF) (env : SetTheory.Env M 3)
    (model : Smdl_d I (env.bound 1) (env.bound 2) (env.bound 0)) :
    Formula.satisfies env (law (𝒞 := 𝒞)) := by
  simp only [law, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_isFunctionFromTo_iff I zf.1,
    sop_sat_l I, senv_update_sat_l I zf.1, sformula_sat_l I zf.1, satisfies_sat_l I zf.1,
    Term.eval_bound, Definitional.Term.eval_newest]
  intro w i a n F k h
  exact append_exists I zf model h.1 h.2.1 h.2.2

end PPAC.Migration.ForcingSeparationBinders
