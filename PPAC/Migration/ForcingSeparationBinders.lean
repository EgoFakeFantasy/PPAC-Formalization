import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Builder
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Satisfaction
import PPAC.Companion.YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.Foundation

namespace PPAC.Migration.ForcingSeparationBinders
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open SetTheory.Internal
set_option autoImplicit false

universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Open the root of an existing formula code. The body is a code for
the actual jump target in the same program and the assignment is updated
at the slot named by the original instruction. -/
theorem exists_at_root (zf : M.Models ZF) {U R c w n F k op i j parent child f : M.Domain}
    (model : Smdl_d I c U R) (whole : Sformula_d I w parent n F k)
    (body : Sformula_d I w child n F j) (edge : M.PairMember I k op F)
    (opcode : Sop_d I 3 op i j) (input : M.IsSetFunctionFromTo I f w U) :
    Satisfies_d I w c parent f ↔
      ∃ x g, M.mem x U ∧ Senv_update_d I f i x g ∧ Satisfies_d I w c child g := by
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  obtain ⟨H, table⟩ := seval_exists_l I zf U R E F whole.2.1.2.1.1
  refine (satisfies_decode_l I zf.1 model whole space).trans
    ((ssat_exists_l I zf whole.2.1 table edge opcode ((space f).mpr input)).trans ?_)
  exact exists_congr fun x => exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
    (satisfies_decode_l I zf.1 model body space).symm

/-- Append the existential instruction before selecting a set structure.
The same program can be used when the candidate assignments are moved to
a larger constructible level. -/
theorem append_exists (zf : M.Models ZF) {w i a n F k : M.Domain}
    (omegaSet : M.IsOmega w) (slot : M.mem i w)
    (body : Sformula_d I w a n F k) :
    ∃ b m G op, Sformula_d I w b m G n ∧ M.PairMember I n op G ∧ Sop_d I 3 op i k ∧
      (∀ t v, M.mem t n → (M.PairMember I t v G ↔ M.PairMember I t v F)) ∧
      ∀ U R c, Smdl_d I c U R → ∀ f, M.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c b f ↔ ∃ x g, M.mem x U ∧ Senv_update_d I f i x g ∧ Satisfies_d I w c a g) := by
  obtain ⟨op, hop⟩ := sop_exists_l I (ZF.modelsKP zf) 3 i k
  obtain ⟨m, G, built, edge⟩ := sfm_node_build_l I zf omegaSet body.2.1
    (Or.inr (Or.inr (Or.inr ⟨i, k, hop, slot, body.2.2⟩)))
  obtain ⟨b, code⟩ := I.total G n
  have parent : Sformula_d I w b m G n := ⟨code, built.program, built.root⟩
  refine ⟨b, m, G, op, parent, edge, hop, ?_, ?_⟩
  · intro t v ht
    exact ⟨fun h => (built.cut.2 t v).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t v).mp h).2⟩
  · intro U R c model f hf
    obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
    obtain ⟨H, table⟩ := seval_exists_l I zf U R E G built.program.2.1.1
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
  obtain ⟨b, m, G, op, parent, edge, opcode, rows, truth⟩ := append_exists I zf h.1 h.2.1 h.2.2
  exact ⟨b, m, G, op, parent, edge, opcode, rows, truth _ _ _ model⟩

/-- A fixed internal program has the same truth on the smaller assignment
space once the larger truth table has witnesses in the smaller domain.
The least counterexample is taken inside the model. -/
theorem agrees_on_closed_substructure (zf : M.Models ZF) {w X Y R S E D n F : M.Domain}
    (program : Sfm_d I w n F) (small : M.IsFunctionSpace I E w X) (large : M.IsFunctionSpace I D w Y)
    (included : M.MemberSubset X Y)
    (relation : ∀ x y, M.mem x X → M.mem y X → (M.PairMember I x y R ↔ M.PairMember I x y S))
    (witness : ∀ r op i j f, M.PairMember I r op F → Sop_d I 3 op i j → M.mem f E →
      (∃ x g, M.mem x Y ∧ Senv_update_d I f i x g ∧ Ssat_d I Y S D F n j g) →
      ∃ x g, M.mem x X ∧ Senv_update_d I f i x g ∧ Ssat_d I Y S D F n j g) :
    ∀ r, M.mem r n → ∀ f, M.mem f E → (Ssat_d I X R E F n r f ↔ Ssat_d I Y S D F n r f) := by
  classical
  let agrees r := ∀ f, M.mem f E → (Ssat_d I X R E F n r f ↔ Ssat_d I Y S D F n r f)
  let ρ : SetTheory.Env M 8 := ⟨Fin.cases X (Fin.cases R (Fin.cases E (Fin.cases Y
    (Fin.cases S (Fin.cases D (Fin.cases F (fun _ => n))))))), fun _ => X⟩
  let bad : UnarySchema 8 := { body := .neg (.forallE (.imp (.mem .newest (.bound 4))
    (.iff (ssat_m (𝒞 := 𝒞) (.bound 2) (.bound 3) (.bound 4) (.bound 8) (.bound 9) (.bound 1) .newest)
      (ssat_m (𝒞 := 𝒞) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest)))) }
  have bad_at r : bad.denote ρ r ↔ ¬ agrees r := by
    simp only [bad, UnarySchema.denote, Formula.satisfies_neg_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_iff_iff,
      ssat_sat_l I zf.1, Term.eval_bound, Definitional.Term.eval_newest]
    rfl
  obtain ⟨B, badRows⟩ := ZF.separation_exists_d zf bad ρ n
  have atB r : M.mem r B ↔ M.mem r n ∧ ¬ agrees r :=
    (badRows r).trans (and_congr_right fun _ => bad_at r)
  intro root inProgram
  change agrees root
  apply Classical.byContradiction
  intro hRoot
  obtain ⟨r, hr, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨root, (atB root).mpr ⟨inProgram, hRoot⟩⟩
  obtain ⟨hrn, hBad⟩ := (atB r).mp hr
  have before j (hj : M.mem j r) : agrees j := by
    apply Classical.byContradiction
    intro h
    exact minimal j ((atB j).mpr ⟨program.2.1.1.transitive r hrn j hj, h⟩) hj
  obtain ⟨op, edge⟩ := (program.2.1.2.2 r).mp hrn
  obtain ⟨H, hH⟩ := seval_exists_l I zf X R E F program.2.1.1
  obtain ⟨J, hJ⟩ := seval_exists_l I zf Y S D F program.2.1.1
  apply hBad
  intro f hf
  have fn := (small f).mp hf
  have hf' := (large f).mpr (fn.mono_target_l I included)
  rcases program.2.2 r op edge with ⟨i, j, opcode, hi, hj⟩ | ⟨i, j, opcode, hi, hj⟩ |
    ⟨i, j, opcode, hi, hj⟩ | ⟨i, j, opcode, hi, hj⟩
  · obtain ⟨x, hx, readX⟩ := fn.2.2 i hi
    obtain ⟨y, hy, readY⟩ := fn.2.2 j hj
    exact (ssat_rel_l I zf program hH edge opcode small hf readX readY).trans
      ((relation x y hx hy).trans (ssat_rel_l I zf program hJ edge opcode large hf' readX readY).symm)
  · obtain ⟨x, _, readX⟩ := fn.2.2 i hi
    obtain ⟨y, _, readY⟩ := fn.2.2 j hj
    exact (ssat_eq_l I zf program hH edge opcode small hf readX readY).trans
      (ssat_eq_l I zf program hJ edge opcode large hf' readX readY).symm
  · exact (ssat_nor_l I zf program hH edge opcode hf).trans
      ((not_congr (or_congr (before i hi f hf) (before j hj f hf))).trans
        (ssat_nor_l I zf program hJ edge opcode hf').symm)
  · have transport x g (hx : M.mem x X) (updated : Senv_update_d I f i x g) :=
      before j hj g ((small g).mpr (updated.function_l I fn hi hx))
    refine (ssat_exists_l I zf program hH edge opcode hf).trans
      (Iff.trans ?_ (ssat_exists_l I zf program hJ edge opcode hf').symm)
    constructor
    · rintro ⟨x, g, hx, updated, result⟩
      exact ⟨x, g, included x hx, updated, (transport x g hx updated).mp result⟩
    · intro result
      obtain ⟨x, g, hx, updated, truth⟩ := witness r op i j f edge opcode hf result
      exact ⟨x, g, hx, updated, (transport x g hx updated).mpr truth⟩

end PPAC.Migration.ForcingSeparationBinders
