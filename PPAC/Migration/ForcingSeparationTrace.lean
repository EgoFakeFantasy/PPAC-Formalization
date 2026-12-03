import PPAC.Migration.CollectionSyntax
import PPAC.Migration.ForcingSeparationTuple
import PPAC.Migration.ForcingSeparationParameters
import PPAC.Migration.ForcingSeparationAssignments
import PPAC.Migration.Internal.BinaryUnionSyntax
import PPAC.Companion.YesMetaZFC.SetTheory.InnerModel.Separation.Tuple
import PPAC.Migration.ForcingSeparationBinders
import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingConstructible
import PPAC.Migration.ForcingCodeSelection
import PPAC.Migration.Internal.ProjectCompilerComplete
import PPAC.Migration.Internal.ProjectCompilerUnique
import PPAC.Migration.Internal.FormulaCodeCaseLogic
import PPAC.Migration.Internal.NaturalDifferencePositive
import PPAC.Migration.NativeProofQuotation
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Satisfaction

namespace PPAC.Migration.ForcingSeparationTrace
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

section DonorBinder
open PPAC.Migration.Internal Source SourceAlgebra OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SetTheory.Internal
open HornBinderSyntax (existsMany existsMany_rename lift_old lift_slot old slot lift assign assign_old assign_slot)

private def programRow : Project.Formula 1 5 :=
  sformula_m (𝒞 := PureKuratowskiProject.convention) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)

private theorem program_row_closed : programRow.FreeClosed := by
  simp -implicitDefEqProofs [programRow]

def programCode : Formula 5 := ProjectDecode.reverse programRow program_row_closed

private def retainedRows {m : Nat} (n F G : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.imp (.mem (.bound 1) (.bound n.succ.succ))
    (.iff (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound G.succ.succ))
      (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound F.succ.succ)))))

private def prefixRow : Project.Formula 1 3 := retainedRows 2 1 0

private theorem prefix_row_closed : prefixRow.FreeClosed := by
  simp -implicitDefEqProofs [prefixRow, retainedRows, Definitional.Formula.FreeClosed, Project.Formula.orderedPairMem]

def programPrefix : Formula 3 := ProjectDecode.reverse prefixRow prefix_row_closed

def prefixSlots {V : Type} (n F G : V) : Fin 3 → V := Fin.cases n (Fin.cases F (fun _ => G))

theorem prefixSlots_comp {V W : Type} (r : V → W) (n F G : V) :
    (fun i => r (prefixSlots n F G i)) = prefixSlots (r n) (r F) (r G) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i <;> rfl

theorem program_prefix_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (n F G : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (prefixSlots n F G) programPrefix ↔
      ∀ t v, N.mem t n → (N.PairMember I t v G ↔ N.PairMember I t v F) := by
  let I := KuratowskiZF.interpretation hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ prefix_row_closed
    (prefixSlots n F G) (fun _ => n)).trans ?_
  simp only [prefixRow, retainedRows, Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff I, Project.Term.eval_bound, Definitional.Term.eval_newest]
  rfl

def codeSlots {V : Type} (w a n F k : V) : Fin 5 → V :=
  Fin.cases w (Fin.cases a (Fin.cases n (Fin.cases F (fun _ => k))))

theorem codeSlots_comp {V W : Type} (r : V → W) (w a n F k : V) :
    (fun i => r (codeSlots w a n F k i)) = codeSlots (r w) (r a) (r n) (r F) (r k) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) i <;> rfl

private theorem programCode_at_rename {m l : Nat} (w a n F k : Fin m) (r : Fin m → Fin l) :
    (programCode.rename (codeSlots w a n F k)).rename r =
      programCode.rename (codeSlots (r w) (r a) (r n) (r F) (r k)) :=
  (rename_comp programCode _ r).trans (congrArg programCode.rename (codeSlots_comp r w a n F k))

private theorem programPrefix_at_rename {m l : Nat} (n F G : Fin m) (r : Fin m → Fin l) :
    (programPrefix.rename (prefixSlots n F G)).rename r =
      programPrefix.rename (prefixSlots (r n) (r F) (r G)) :=
  (rename_comp programPrefix _ r).trans (congrArg programPrefix.rename (prefixSlots_comp r n F G))

theorem program_code_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (w a n F k : M.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (codeSlots w a n F k) programCode ↔
      Sformula_d (KuratowskiZF.interpretation hM) w a n F k := by
  let I := KuratowskiZF.interpretation hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ program_row_closed
    (codeSlots w a n F k) (fun _ => w)).trans ?_
  simp only [programRow, sformula_sat_l I (ModelTransfer.extensionality hM), Project.Term.eval_bound]
  rfl

private theorem table_restriction {N : SetTheory.Structure.{0}} {C : Project.OrderedPairConvention}
    {I : C.Interpretation N} {w n F G : N.Domain} (first : Sfm_d I w n F)
    (rows : ∀ t op, N.mem t n → (N.PairMember I t op G ↔ N.PairMember I t op F)) :
    N.IsRestrictionOf I F G n :=
  ⟨first.2.1.2.1.1, fun t op =>
    ⟨fun h =>
      let ht := (first.2.1.2.2 t).mpr ⟨op, h⟩
      ⟨ht, (rows t op ht).mpr h⟩, fun h => (rows t op h.1).mp h.2⟩⟩

private def instructionRow (opcode : Nat) : Project.Formula 1 5 :=
  (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 3) (.bound 0) (.bound 2)).conj
    (sop_m (𝒞 := PureKuratowskiProject.convention) opcode (.bound 0) (.bound 4) (.bound 1))

private theorem instruction_row_closed (opcode : Nat) : (instructionRow opcode).FreeClosed := by
  simp -implicitDefEqProofs [instructionRow, Definitional.Formula.FreeClosed, Project.Formula.orderedPairMem]

def programInstruction (opcode : Nat) : Formula 5 :=
  ProjectDecode.reverse (instructionRow opcode) (instruction_row_closed opcode)

theorem instruction_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (opcode : Nat) (i n G j op : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (codeSlots i n G j op) (programInstruction opcode) ↔
      N.PairMember I n op G ∧ Sop_d I opcode op i j := by
  let I := KuratowskiZF.interpretation hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ (instruction_row_closed opcode)
    (codeSlots i n G j op) (fun _ => i)).trans ?_
  simp only [instructionRow, Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I, sop_sat_l I, Project.Term.eval_bound]
  rfl

private def appendResultAt {m : Nat} (opcode : Nat) (w i n F j a len G op : Fin m) : Formula m :=
  (programCode.rename (codeSlots w a len G n)).conj
    (((programInstruction opcode).rename (codeSlots i n G j op)).conj
      (programPrefix.rename (prefixSlots n F G)))

private theorem appendResultAt_rename {m l : Nat} (opcode : Nat) (w i n F j a len G op : Fin m)
    (r : Fin m → Fin l) :
    (appendResultAt opcode w i n F j a len G op).rename r =
      appendResultAt opcode (r w) (r i) (r n) (r F) (r j) (r a) (r len) (r G) (r op) := by
  simp only [appendResultAt, Source.Formula.rename, rename_comp, codeSlots_comp, prefixSlots_comp]

def appendedOp (opcode : Nat) : Formula 5 :=
  existsMany 4 (appendResultAt opcode (old 4 0) (old 4 1) (old 4 2) (old 4 3) (old 4 4)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

def appendedExists : Formula 5 := appendedOp 3

def appendedNor : Formula 5 := appendedOp 2

def appendedAtom (equality : Bool) : Formula 5 := appendedOp (if equality then 1 else 0)

theorem source_omega {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (v : Fin m → M.Carrier .set) (w : Fin m)
    (hw : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (omega w)) :
    (Project.FirstOrderSemantics.reduct M).IsOmega (v w) := by
  let N := Project.FirstOrderSemantics.reduct M
  have eqMembers (a b : N.Domain) : a = b ↔ N.SameMembers a b :=
    ⟨fun h => h ▸ (fun _ => Iff.rfl), (ModelTransfer.extensionality hM).eq_of_same_members a b⟩
  simpa only [OmegaSyntax.omega, OmegaSyntax.isInductive,
    OmegaSyntax.zeroIn, OmegaSyntax.empty, OmegaSyntax.stepIn, OmegaSyntax.successor, InsertSyntax.insert,
    RestrictionSyntax.subset, Source.Formula.neg, Source.Formula.iff, Source.Formula.Realize,
    Fin.lastCases_last, Fin.lastCases_castSucc, Structure.IsOmega, Structure.IsInductive,
    Structure.SuccessorOf, Structure.MemberSubset, eqMembers, iff_def, not_false_eq_true, imp_false,
    and_comm] using hw

theorem specialize_native {m n : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w : Fin m) (law : Formula n) (args : Fin n → Fin m)
    (cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close)) : Derives Γ (law.rename args) := by
  apply specialize_close law args
  apply Derives.weaken _ (of_eq (closed_rename law.close (fun _ : Fin 1 => w))
    (Derives.rename (fun _ : Fin 1 => w) (ReverseZFReplay.source_sentence cert)))
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact hZ _ ⟨s, hs, (closed_rename s (fun _ : Fin 1 => w)).symm⟩

/-- Composition of instruction-table extensions at the original row indices. -/
def programPrefixChain {m} (w a n F i b len G j H : Fin m) : Formula m :=
  (programCode.rename (codeSlots w a n F i)).imp
    ((programCode.rename (codeSlots w b len G j)).imp
      ((programPrefix.rename (prefixSlots n F G)).imp
        ((programPrefix.rename (prefixSlots len G H)).imp
          (programPrefix.rename (prefixSlots n F H)))))

private theorem program_prefix_chain_native {m} (w a n F i b len G j H : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (programPrefixChain w a n F i b len G j H).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v p q hFG hGH
  rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at p q
  rw [DefinableMinimaChoice.realize_rename, prefixSlots_comp] at hFG hGH ⊢
  have pCode := (program_code_realizes hM (v w) (v a) (v n) (v F) (v i)).mp p
  have qCode := (program_code_realizes hM (v w) (v b) (v len) (v G) (v j)).mp q
  have fg := (program_prefix_realizes hM (v n) (v F) (v G)).mp hFG
  have gh := (program_prefix_realizes hM (v len) (v G) (v H)).mp hGH
  have span := sfm_prefix_subset_l (KuratowskiZF.interpretation hM) pCode.2.1 qCode.2.1
    (table_restriction pCode.2.1 fg)
  exact (program_prefix_realizes hM (v n) (v F) (v H)).mpr fun t op ht =>
    (gh t op (span t ht)).trans (fg t op ht)

/-- Compose two certified extensions on the original row indices. The two
program codes give the original and intermediate table domains. -/
theorem program_prefix_trans {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a n F i b len G j H : Fin m)
    (first : Derives Γ (programCode.rename (codeSlots w a n F i)))
    (second : Derives Γ (programCode.rename (codeSlots w b len G j)))
    (oldRows : Derives Γ (programPrefix.rename (prefixSlots n F G)))
    (newRows : Derives Γ (programPrefix.rename (prefixSlots len G H))) :
    Derives Γ (programPrefix.rename (prefixSlots n F H)) := by
  let step := programPrefixChain w a n F i b len G j H
  have cert := program_prefix_chain_native w a n F i b len G j H
  have proof := of_eq (Reverse.source_rename_id step) (specialize_native hZ w step id cert)
  exact .impE (.impE (.impE (.impE proof first) second) oldRows) newRows

private theorem append_result_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat} (v : Fin m → M.Carrier .set)
    (opcode : Nat) (w i n F j a len G op : Fin m) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem v (appendResultAt opcode w i n F j a len G op) ↔
      Sformula_d I (v w) (v a) (v len) (v G) (v n) ∧
      N.PairMember I (v n) (v op) (v G) ∧ Sop_d I opcode (v op) (v i) (v j) ∧
      ∀ t p, N.mem t (v n) → (N.PairMember I t p (v G) ↔ N.PairMember I t p (v F)) := by
  let N := Project.FirstOrderSemantics.reduct M
  change (Formula.Realize N.mem v (programCode.rename (codeSlots w a len G n)) ∧
    Formula.Realize N.mem v ((programInstruction opcode).rename (codeSlots i n G j op)) ∧
    Formula.Realize N.mem v (programPrefix.rename (prefixSlots n F G))) ↔ _
  simp only [DefinableMinimaChoice.realize_rename, codeSlots_comp, prefixSlots_comp]
  exact (and_congr (program_code_realizes hM (v w) (v a) (v len) (v G) (v n))
    (and_congr (instruction_realizes hM opcode (v i) (v n) (v G) (v j) (v op))
      (program_prefix_realizes hM (v n) (v F) (v G)))).trans (and_congr Iff.rfl and_assoc)

private theorem appended_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (opcode : Nat) (w i n F k : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (codeSlots w i n F k) (appendedOp opcode) ↔
      ∃ a len G op, Sformula_d I w a len G n ∧ N.PairMember I n op G ∧ Sop_d I opcode op i k ∧
        ∀ t v, N.mem t n → (N.PairMember I t v G ↔ N.PairMember I t v F) := by
  let N := Project.FirstOrderSemantics.reduct M
  change (∃ a len G op, Formula.Realize N.mem
    (Fin.lastCases op (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a (codeSlots w i n F k)))))
    (appendResultAt opcode (old 4 0) (old 4 1) (old 4 2) (old 4 3) (old 4 4)
      (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))) ↔ _
  refine exists_congr fun a => exists_congr fun len => exists_congr fun G => exists_congr fun op => ?_
  exact append_result_realizes hM
    (Fin.lastCases op (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a (codeSlots w i n F k)))))
    opcode (old 4 0) (old 4 1) (old 4 2) (old 4 3) (old 4 4)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)

/-- Open a single append record in the source theory. All three proofs use
the same new code, length, table and instruction witnesses. -/
theorem with_appended_program {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (opcode : Nat) (w i n F j : Fin m)
    (packed : Derives Γ ((appendedOp opcode).rename (codeSlots w i n F j))) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a len G op : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (programCode.rename (codeSlots (r w) a len G (r n))) →
      Derives Δ ((programInstruction opcode).rename (codeSlots (r i) (r n) G (r j) op)) →
      Derives Δ (programPrefix.rename (prefixSlots (r n) (r F) G)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let args := codeSlots w i n F j
  have w0 : args 0 = w := rfl
  have i1 : args 1 = i := rfl
  have n2 : args 2 = n := rfl
  have f3 : args 3 = F := rfl
  have j4 : args 4 = j := rfl
  have opened := packed
  change Derives Γ ((appendedOp opcode).rename args) at opened
  simp only [appendedOp, existsMany_rename, appendResultAt_rename, lift_old, lift_slot, w0, i1, n2, f3, j4]
    at opened
  refine NativeProofQuotation.eliminate_objects hZ 4
    (fun r v => appendResultAt opcode (r w) (r i) (r n) (r F) (r j) (v 0) (v 1) (v 2) (v 3))
    opened out ?_
  intro l Δ r v zf move cert
  exact use r (v 0) (v 1) (v 2) (v 3) zf move
    (.conjL cert) (.conjL (.conjR cert)) (.conjR (.conjR cert))

private def appendLaw (binder : Bool) : Formula 6 :=
  (omega 0).imp ((Formula.mem 1 (if binder then 0 else 3)).imp ((programCode.rename (codeSlots 0 2 3 4 5)).imp
    ((appendedOp (if binder then 3 else 2)).rename (codeSlots 0 1 3 4 5))))

private theorem append_kernel (binder : Bool) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (appendLaw binder).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  have ext := ModelTransfer.extensionality hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v hw hi body
  have ω := source_omega hM v 0 hw
  rw [DefinableMinimaChoice.realize_rename] at body ⊢
  have child := (ForcingCodeSelection.decode_realizes hM Fin.rev _ program_row_closed
    (v ∘ codeSlots 0 2 3 4 5) (fun _ => v 0)).mp body
  simp only [programRow, sformula_sat_l I ext, Project.Term.eval_bound] at child
  have valid : Sformula_d I (v 0) (v 2) (v 3) (v 4) (v 5) := by
    change Sformula_d I (v 0) (v 2) (v 3) (v 4) (v 5) at child
    exact child
  rw [codeSlots_comp]
  apply (appended_realizes hM (if binder then 3 else 2) (v 0) (v 1) (v 3) (v 4) (v 5)).mpr
  cases binder
  · obtain ⟨op, instruction⟩ := sop_exists_l I (ZF.modelsKP zf) 2 (v 1) (v 5)
    obtain ⟨len, G, built, edge⟩ := sfm_node_build_l I zf ω valid.2.1
      (Or.inr (Or.inr (Or.inl ⟨v 1, v 5, instruction, hi, valid.2.2⟩)))
    obtain ⟨a, code⟩ := I.total G (v 3)
    exact ⟨a, len, G, op, ⟨code, built.program, built.root⟩, edge, instruction, fun t c ht =>
      ⟨fun h => (built.cut.2 t c).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t c).mp h).2⟩⟩
  · obtain ⟨parent, m, G, op, program, root, instruction, rows, _⟩ :=
      ForcingSeparationBinders.append_exists I zf ω hi valid
    exact ⟨parent, m, G, op, program, root, instruction, rows⟩

set_option maxHeartbeats 1200000 in
private theorem append_from_program {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (binder : Bool) (w i a n F k : Fin m) (hw : Derives Γ (omega w))
    (hi : Derives Γ (.mem i (if binder then w else n)))
    (body : Derives Γ (programCode.rename (codeSlots w a n F k))) :
    Derives Γ ((appendedOp (if binder then 3 else 2)).rename (codeSlots w i n F k)) := by
  let args : Fin 6 → Fin m := Fin.cases w (codeSlots i a n F k)
  have atArgs := specialize_native hZ w (appendLaw binder) args (append_kernel binder)
  have w0 : args 0 = w := rfl
  have i1 : args 1 = i := rfl
  have a2 : args 2 = a := rfl
  have n3 : args 3 = n := rfl
  have f4 : args 4 = F := rfl
  have k5 : args 5 = k := rfl
  have rule : Derives Γ ((omega w).imp ((Formula.mem i (if binder then w else n)).imp
      ((programCode.rename (codeSlots w a n F k)).imp
        ((appendedOp (if binder then 3 else 2)).rename (codeSlots w i n F k))))) := by
    cases binder <;> simpa only [appendLaw, if_false, if_true, Bool.false_eq_true, Source.Formula.rename, omega_rename, rename_comp,
      codeSlots_comp, w0, i1, a2, n3, f4, k5] using atArgs
  exact .impE (.impE (.impE rule hw) hi) body

/-- Append the donor existential instruction while retaining the child's program. -/
theorem append_exists_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i a n F k : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (body : Derives Γ (programCode.rename (codeSlots w a n F k))) :
    Derives Γ (appendedExists.rename (codeSlots w i n F k)) :=
  append_from_program hZ true w i a n F k hw hi body

private def existsEvaluationBody : Project.Formula 1 8 :=
  let model : Project.Formula 1 8 := smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 1) (.bound 3) (.bound 2)
  let input : Project.Formula 1 8 := Project.Formula.isFunctionFromTo PureKuratowskiProject.convention
    .newest (.bound 7) (.bound 3)
  let parent : Project.Formula 1 8 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 7) (.bound 1) (.bound 4) .newest
  let updated : Project.Formula 1 10 := senv_update_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 2) (.bound 7) (.bound 1) .newest
  let child : Project.Formula 1 10 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 9) (.bound 3) (.bound 8) .newest
  let result : Project.Formula 1 8 :=
    .existsE (.existsE (.conj (.mem (.bound 1) (.bound 5)) (.conj updated child)))
  .imp (model.conj input) (.iff parent result)

private def existsEvaluationRow : Project.Formula 1 4 :=
  .forallE (.forallE (.forallE (.forallE existsEvaluationBody)))

private theorem exists_evaluation_body_closed : existsEvaluationBody.FreeClosed := by
  simp -implicitDefEqProofs [existsEvaluationBody, Definitional.Formula.FreeClosed, Project.Formula.isFunctionFromTo]

private theorem exists_evaluation_row_closed : existsEvaluationRow.FreeClosed := by
  simpa only [existsEvaluationRow, Definitional.Formula.FreeClosed] using exists_evaluation_body_closed

/-- Evaluate an appended existential with the original assignment and the
single update selected by the actual binder slot. -/
def existsEvaluation : Formula 4 := ProjectDecode.reverse existsEvaluationRow exists_evaluation_row_closed

def existsEvalSlots {V : Type} (w child i parent : V) : Fin 4 → V :=
  Fin.cases w (Fin.cases child (Fin.cases i (fun _ => parent)))

theorem existsEvalSlots_comp {V W : Type} (r : V → W) (w child i parent : V) :
    (fun k => r (existsEvalSlots w child i parent k)) = existsEvalSlots (r w) (r child) (r i) (r parent) := by
  funext k
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_))) k <;> rfl

private def existsEvaluationInputRow : Project.Formula 1 5 :=
  (smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 1) (.bound 3) (.bound 2)).conj
    (Project.Formula.isFunctionFromTo PureKuratowskiProject.convention .newest (.bound 4) (.bound 3))

private theorem exists_evaluation_input_closed : existsEvaluationInputRow.FreeClosed := by
  simp -implicitDefEqProofs [existsEvaluationInputRow, Definitional.Formula.FreeClosed, Project.Formula.isFunctionFromTo]

def existsEvaluationInputAt {m : Nat} (w U R c f : Fin m) : Formula m :=
  (ProjectDecode.reverse existsEvaluationInputRow exists_evaluation_input_closed).rename
    (Fin.lastCases f (existsEvalSlots w U R c))

derive_rename existsEvaluationInputAt {m l : Nat} (w U R c f : Fin m) (r : Fin m → Fin l) by
  have slots : (fun j => r (Fin.lastCases f (existsEvalSlots w U R c) j)) =
      Fin.lastCases (r f) (existsEvalSlots (r w) (r U) (r R) (r c)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last]
    · simpa only [Fin.lastCases_castSucc] using congrFun (existsEvalSlots_comp r w U R c) k
  simp only [existsEvaluationInputAt, rename_comp, slots]

theorem exists_evaluation_input_at_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (w U R c f : Fin m) (v : Fin m → M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem v (existsEvaluationInputAt w U R c f) ↔
      Smdl_d I (v c) (v U) (v R) ∧ N.IsSetFunctionFromTo I (v f) (v w) (v U) := by
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  let slots : Fin 5 → Fin m := Fin.lastCases f (existsEvalSlots w U R c)
  refine (DefinableMinimaChoice.realize_rename N.mem _ slots v).trans
    ((ForcingCodeSelection.decode_realizes hM Fin.rev existsEvaluationInputRow
      exists_evaluation_input_closed (v ∘ slots) (fun _ => v w)).trans ?_)
  simp only [existsEvaluationInputRow, Project.Formula.satisfies_conj_iff, smdl_sat_l I,
    Project.Formula.satisfies_isFunctionFromTo_iff I (ModelTransfer.extensionality hM),
    Project.Term.eval_bound] <;> rfl

/-- The model, relation, structure code and assignment in the actual
existential evaluation, in the order introduced by the original block. -/
def existsEvaluationAt {m : Nat} (w child i parent U R c f : Fin m) : Formula m :=
  let base := existsEvalSlots w child i parent
  let values := existsEvalSlots U R c f
  (ProjectDecode.reverse existsEvaluationBody exists_evaluation_body_closed).rename
    (assign 4 values ∘ lift 4 base)

/-- Read the two actual witnesses of the existential at one assignment:
the bound value and the resulting assignment used by the child. -/
theorem exists_evaluation_at_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (w child i parent U R c f : Fin m)
    (v : Fin m → M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem v (existsEvaluationAt w child i parent U R c f) ↔
      (Smdl_d I (v c) (v U) (v R) ∧ N.IsSetFunctionFromTo I (v f) (v w) (v U) →
        (Satisfies_d I (v w) (v c) (v parent) (v f) ↔
          ∃ x g, N.mem x (v U) ∧ Senv_update_d I (v f) (v i) x g ∧
            Satisfies_d I (v w) (v c) (v child) g)) := by
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  let base := existsEvalSlots w child i parent
  let values := existsEvalSlots U R c f
  let env : Fin 8 → M.Carrier .set := v ∘ assign 4 values ∘ lift 4 base
  have field (j : Fin 4) : env (old 4 j) = v (base j) := by
    simp only [env, Function.comp_apply, lift_old, assign_old]
  have input (j : Fin 4) : env (slot 4 j) = v (values j) := by
    simp only [env, Function.comp_apply, lift_slot, assign_slot]
  have left : ∀ j : Fin 4, (old 4 j : Fin 8) = j.castAdd 4 := by decide
  have right : ∀ j : Fin 4, (slot 4 j : Fin 8) = j.natAdd 4 := by decide
  have layout : env = (fun j => Fin.addCases (m := 4) (n := 4)
      (motive := fun _ => M.Carrier .set) (v ∘ base) (v ∘ values) j) := by
    funext j
    refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun k => ?_) j
    · rw [Fin.addCases_left, ← left k]
      exact field k
    · rw [Fin.addCases_right, ← right k]
      exact input k
  have decode := ForcingCodeSelection.decode_realizes hM Fin.rev existsEvaluationBody
    exists_evaluation_body_closed env (fun _ => v w)
  refine (DefinableMinimaChoice.realize_rename N.mem
    (ProjectDecode.reverse existsEvaluationBody exists_evaluation_body_closed)
    (assign 4 values ∘ lift 4 base) v).trans (decode.trans ?_)
  rw [layout]
  simp only [existsEvaluationBody, Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_exists_iff, Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I (ModelTransfer.extensionality hM), smdl_sat_l I,
    satisfies_sat_l I (ModelTransfer.extensionality hM), senv_update_sat_l I (ModelTransfer.extensionality hM),
    Project.Term.eval_bound, Definitional.Term.eval_newest] <;> rfl

private theorem exists_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (w child i parent : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (existsEvalSlots w child i parent) existsEvaluation ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c parent f ↔
          ∃ x g, N.mem x U ∧ Senv_update_d I f i x g ∧ Satisfies_d I w c child g) := by
  let I := KuratowskiZF.interpretation hM
  have ext := ModelTransfer.extensionality hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ exists_evaluation_row_closed
    (existsEvalSlots w child i parent) (fun _ => w)).trans ?_
  simp only [existsEvaluationRow, existsEvaluationBody, Project.Formula.satisfies_forall_iff, Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_mem_iff, Project.Formula.satisfies_isFunctionFromTo_iff I ext, smdl_sat_l I,
    satisfies_sat_l I ext, senv_update_sat_l I ext, Project.Term.eval_bound, Definitional.Term.eval_newest, and_imp]
  rfl

private theorem appended_exists_evaluation_at {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {w child i n F k parent len G op : M.Carrier .set} :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Sformula_d I w child n F k → Sformula_d I w parent len G n →
    N.PairMember I n op G → Sop_d I 3 op i k →
    (∀ t v, N.mem t n → (N.PairMember I t v G ↔ N.PairMember I t v F)) →
    Formula.Realize N.mem (existsEvalSlots w child i parent) existsEvaluation := by
  intro N I body whole edge opcode kept
  have zf := ModelTransfer.project_models_iff.mp hM
  apply (exists_evaluation_realizes hM w child i parent).mpr
  intro U R c f model input
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  obtain ⟨H, table⟩ := seval_exists_l I zf U R E G whole.2.1.2.1.1
  refine (satisfies_decode_l I zf.1 model whole space).trans
    ((ssat_exists_l I zf whole.2.1 table edge opcode ((space f).mpr input)).trans ?_)
  exact exists_congr fun x => exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
    (ssat_prefix_l I zf body.2.1 whole.2.1 (table_restriction body.2.1 kept) body.2.2 g).symm.trans
      (satisfies_decode_l I zf.1 model body space).symm

private theorem appended_exists_evaluation_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w child i n F k parent len G op : Fin m)
    (body : Derives Γ (programCode.rename (codeSlots w child n F k)))
    (whole : Derives Γ (programCode.rename (codeSlots w parent len G n)))
    (instruction : Derives Γ ((programInstruction 3).rename (codeSlots i n G k op)))
    (kept : Derives Γ (programPrefix.rename (prefixSlots n F G))) :
    Derives Γ (existsEvaluation.rename (existsEvalSlots w child i parent)) := by
  let law := (programCode.rename (codeSlots w child n F k)).imp
    ((appendResultAt 3 w i n F k parent len G op).imp (existsEvaluation.rename (existsEvalSlots w child i parent)))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v before after
    rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at before
    rw [DefinableMinimaChoice.realize_rename, existsEvalSlots_comp]
    have childCode := (program_code_realizes hM (v w) (v child) (v n) (v F) (v k)).mp before
    obtain ⟨parentCode, edge, opcode, rows⟩ := append_result_realizes hM v 3 w i n F k parent len G op |>.mp after
    exact appended_exists_evaluation_at hM childCode parentCode edge opcode rows
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE (.impE proof body) (.conjI whole (.conjI instruction kept))

/-- The actual appended code, its retained child and the evaluation of the
new root are available together in the object proof. -/
def ExistsProgramAssembly {m} (Γ : Context m) (w i : Fin m) : Prop :=
  ∀ child n F k : Fin m, Derives Γ (programCode.rename (codeSlots w child n F k)) →
    ∀ out : Formula m,
      (∀ {l} {Δ : Context l} (r : Fin m → Fin l) (parent len G : Fin l),
        ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
        Derives Δ (programCode.rename (codeSlots (r w) parent len G (r n))) →
        Derives Δ (programPrefix.rename (prefixSlots (r n) (r F) G)) →
        Derives Δ (existsEvaluation.rename (existsEvalSlots (r w) (r child) (r i) parent)) →
        Derives Δ (out.rename r)) → Derives Γ out

theorem exists_program_assembly {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) : ExistsProgramAssembly Γ w i := by
  intro child n F k body out use
  refine with_appended_program hZ 3 w i n F k (append_exists_source hZ w i child n F k hw hi body) out ?_
  intro l Δ r parent len G op zf move whole instruction kept
  have earlier : Derives Δ (programCode.rename (codeSlots (r w) (r child) (r n) (r F) (r k))) := by
    simpa only [rename_comp, codeSlots_comp] using move body
  exact use r parent len G zf move whole kept
    (appended_exists_evaluation_source zf (r w) (r child) (r i) (r n) (r F) (r k) parent len G op
      earlier whole instruction kept)

/-- Append NOR on two roots of the same program. Equal roots yield negation. -/
theorem append_nor_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i a n F k : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i n))
    (body : Derives Γ (programCode.rename (codeSlots w a n F k))) :
    Derives Γ (appendedNor.rename (codeSlots w i n F k)) :=
  append_from_program hZ false w i a n F k hw hi body

private def atomicRow (equality : Bool) : Project.Formula 1 3 :=
  let valid : Project.Formula 1 8 := sformula_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 7) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
  let edge : Project.Formula 1 8 := Project.Formula.orderedPairMem PureKuratowskiProject.convention
    (.bound 1) (.bound 0) (.bound 2)
  let opcode : Project.Formula 1 8 := sop_m (𝒞 := PureKuratowskiProject.convention)
    (if equality then 1 else 0) (.bound 0) (.bound 6) (.bound 5)
  .existsE (.existsE (.existsE (.existsE (.existsE (.conj valid (.conj edge opcode))))))

private theorem atomic_row_closed (equality : Bool) : (atomicRow equality).FreeClosed := by
  simp -implicitDefEqProofs [atomicRow, Definitional.Formula.FreeClosed, Project.Formula.orderedPairMem]

def atomProgram (equality : Bool) : Formula 3 :=
  ProjectDecode.reverse (atomicRow equality) (atomic_row_closed equality)

private def atomSlots {V : Type} (w i j : V) : Fin 3 → V :=
  Fin.cases w (Fin.cases i (fun _ => j))

theorem atom_program_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (equality : Bool) (w i j : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (atomSlots w i j) (atomProgram equality) ↔
      ∃ a n F k op, Sformula_d I w a n F k ∧ N.PairMember I k op F ∧ Sop_d I (if equality then 1 else 0) op i j := by
  let I := KuratowskiZF.interpretation hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ (atomic_row_closed equality)
    (atomSlots w i j) (fun _ => w)).trans ?_
  simp only [atomicRow, Project.Formula.satisfies_exists_iff, Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,
    sformula_sat_l I (ModelTransfer.extensionality hM), sop_sat_l I, Project.Term.eval_bound]
  rfl

private def atomLaw (equality : Bool) : Formula 3 :=
  (omega 0).imp ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp (atomProgram equality)))

private theorem atom_kernel (equality : Bool) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (atomLaw equality).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v hw hi hj
  have ω := source_omega hM v 0 hw
  have env : atomSlots (v 0) (v 1) (v 2) = v := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) i <;> rfl
  rw [← env]
  apply (atom_program_realizes hM equality (v 0) (v 1) (v 2)).mpr
  cases equality
  · exact sformula_rel_l I zf ω hi hj
  · obtain ⟨z, hz⟩ := KP.exists_empty (ZF.modelsKP zf)
    have empty : Sfm_d I (v 0) z z :=
      ⟨num_mem_l zf.1 ω (show Num_d 0 z from hz), Structure.IsSequenceOfLength.empty I hz,
        fun _ _ h => h.elim fun p hp => (hz p hp.2).elim⟩
    obtain ⟨op, instruction⟩ := sop_exists_l I (ZF.modelsKP zf) 1 (v 1) (v 2)
    obtain ⟨n, F, built, edge⟩ := sfm_node_build_l I zf ω empty (Or.inr (Or.inl ⟨v 1, v 2, instruction, hi, hj⟩))
    obtain ⟨a, code⟩ := I.total F z
    exact ⟨a, n, F, z, op, ⟨code, built.program, built.root⟩, edge, instruction⟩

private theorem atom_program_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (w i j : Fin m) (hw : Derives Γ (omega w))
    (hi : Derives Γ (.mem i w)) (hj : Derives Γ (.mem j w)) :
    Derives Γ ((atomProgram equality).rename (atomSlots w i j)) := by
  have rule : Derives Γ ((omega w).imp ((Formula.mem i w).imp ((Formula.mem j w).imp
      ((atomProgram equality).rename (atomSlots w i j))))) := by
    have w0 : atomSlots w i j 0 = w := rfl
    have i1 : atomSlots w i j 1 = i := rfl
    have j2 : atomSlots w i j 2 = j := rfl
    simpa only [atomLaw, Source.Formula.rename, omega_rename, w0, i1, j2] using
      specialize_native hZ w (atomLaw equality) (atomSlots w i j) (atom_kernel equality)
  exact .impE (.impE (.impE rule hw) hi) hj

private theorem binary_kinds (kind : Fin 4) : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by
  have h : kind.val = 0 ∨ kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

def binaryTruth (kind : Fin 4) (p q : Prop) : Prop :=
  match kind.val with
  | 0 => p ∧ q
  | 1 => p ∨ q
  | 2 => p → q
  | _ => p ↔ q

theorem binary_truth_congr (kind : Fin 4) {p q p' q' : Prop}
    (left : p ↔ p') (right : q ↔ q') : binaryTruth kind p q ↔ binaryTruth kind p' q' := by
  rcases binary_kinds kind with rfl | rfl | rfl | rfl
  · exact and_congr left right
  · exact or_congr left right
  · exact imp_congr left right
  · exact iff_congr left right

private def binaryOp {n : Nat} (kind : Fin 4) (p q : Project.Formula 1 n) : Project.Formula 1 n :=
  match kind.val with
  | 0 => p.conj q
  | 1 => p.disj q
  | 2 => p.imp q
  | _ => p.iff q

private theorem binary_op_realizes {N : SetTheory.Structure.{0}} {n : Nat} (kind : Fin 4)
    (env : SetTheory.Env N n) (p q : Project.Formula 1 n) :
    Project.Formula.satisfies env (binaryOp kind p q) ↔
      binaryTruth kind (Project.Formula.satisfies env p) (Project.Formula.satisfies env q) := by
  rcases binary_kinds kind with rfl | rfl | rfl | rfl
  · exact Project.Formula.satisfies_conj_iff env p q
  · exact Project.Formula.satisfies_disj_iff env p q
  · exact Project.Formula.satisfies_imp_iff env p q
  · exact Project.Formula.satisfies_iff_iff env p q

private def binaryEvaluationRowFor (connect : Project.Formula 1 8 → Project.Formula 1 8 → Project.Formula 1 8) :
    Project.Formula 1 4 :=
  let model : Project.Formula 1 8 := smdl_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 1) (.bound 3) (.bound 2)
  let assignment : Project.Formula 1 8 := Project.Formula.isFunctionFromTo PureKuratowskiProject.convention
    (.bound 0) (.bound 7) (.bound 3)
  let sat (a : Fin 8) := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 7) (.bound 1) (.bound a) (.bound 0)
  .forallE (.forallE (.forallE (.forallE
    (.imp (model.conj assignment) ((sat 4).iff (connect (sat 6) (sat 5)))))))

private abbrev binaryEvaluationRow (kind : Fin 4) : Project.Formula 1 4 :=
  binaryEvaluationRowFor (binaryOp kind)

private theorem binary_evaluation_row_closed (kind : Fin 4) : (binaryEvaluationRow kind).FreeClosed := by
  rcases binary_kinds kind with rfl | rfl | rfl | rfl <;>
    simp -implicitDefEqProofs [binaryEvaluationRow, binaryEvaluationRowFor, binaryOp, Definitional.Formula.FreeClosed,
      Project.Formula.isFunctionFromTo]

def binaryEvaluation (kind : Fin 4) : Formula 4 :=
  ProjectDecode.reverse (binaryEvaluationRow kind) (binary_evaluation_row_closed kind)

def evaluationSlots {V : Type} (w x y a : V) : Fin 4 → V :=
  Fin.cases w (Fin.cases x (Fin.cases y (fun _ => a)))

theorem evaluationSlots_comp {V W : Type} (r : V → W) (w x y a : V) :
    (fun k => r (evaluationSlots w x y a k)) = evaluationSlots (r w) (r x) (r y) (r a) := by
  funext k
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_))) k <;> rfl

theorem binary_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (kind : Fin 4) (w x y a : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (evaluationSlots w x y a) (binaryEvaluation kind) ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c a f ↔ binaryTruth kind (Satisfies_d I w c x f) (Satisfies_d I w c y f)) := by
  let I := KuratowskiZF.interpretation hM
  have ext := ModelTransfer.extensionality hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ (binary_evaluation_row_closed kind)
    (evaluationSlots w x y a) (fun _ => w)).trans ?_
  simp only [binaryEvaluationRow, binaryEvaluationRowFor, binary_op_realizes, Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I ext, smdl_sat_l I, satisfies_sat_l I ext,
    Project.Term.eval_bound, and_imp]
  rfl

private def norEvaluationRow : Project.Formula 1 4 := binaryEvaluationRowFor (fun p q => (p.disj q).neg)

private theorem nor_evaluation_row_closed : norEvaluationRow.FreeClosed := by
  simp -implicitDefEqProofs [norEvaluationRow, binaryEvaluationRowFor, Definitional.Formula.FreeClosed,
    Project.Formula.isFunctionFromTo]

def norEvaluation : Formula 4 := ProjectDecode.reverse norEvaluationRow nor_evaluation_row_closed

theorem nor_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (w x y a : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (evaluationSlots w x y a) norEvaluation ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c a f ↔ ¬ (Satisfies_d I w c x f ∨ Satisfies_d I w c y f)) := by
  let I := KuratowskiZF.interpretation hM
  have ext := ModelTransfer.extensionality hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ nor_evaluation_row_closed
    (evaluationSlots w x y a) (fun _ => w)).trans ?_
  simp only [norEvaluationRow, binaryEvaluationRowFor, Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_neg_iff, Project.Formula.satisfies_disj_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I ext, smdl_sat_l I, satisfies_sat_l I ext,
    Project.Term.eval_bound, and_imp]
  rfl

private theorem nor_program_evaluation_at {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {w n F x y i j a len G k op : M.Carrier .set} :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Sformula_d I w x n F i → Sformula_d I w y n F j → Sformula_d I w a len G k →
    N.PairMember I k op G → Sop_d I 2 op i j →
    (∀ t v, N.mem t n → (N.PairMember I t v G ↔ N.PairMember I t v F)) →
    Formula.Realize N.mem (evaluationSlots w x y a) norEvaluation := by
  intro N I left right whole edge instr rows
  have zf := ModelTransfer.project_models_iff.mp hM
  apply (nor_evaluation_realizes hM w x y a).mpr
  intro U R c f model input
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  obtain ⟨H, table⟩ := seval_exists_l I zf U R E G whole.2.1.2.1.1
  have cut := table_restriction left.2.1 rows
  refine (satisfies_decode_l I zf.1 model whole space).trans
    ((ssat_nor_l I zf whole.2.1 table edge instr ((space f).mpr input)).trans ?_)
  exact not_congr (or_congr
    ((ssat_prefix_l I zf left.2.1 whole.2.1 cut left.2.2 f).symm.trans (satisfies_decode_l I zf.1 model left space).symm)
    ((ssat_prefix_l I zf right.2.1 whole.2.1 cut right.2.2 f).symm.trans (satisfies_decode_l I zf.1 model right space).symm))

set_option maxHeartbeats 1100000 in
theorem negation_evaluation_from_instruction {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w child n F k parent len G root op : Fin m)
    (before : Derives Γ (programCode.rename (codeSlots w child n F k)))
    (after : Derives Γ (programCode.rename (codeSlots w parent len G root)))
    (instruction : Derives Γ ((programInstruction 2).rename (codeSlots k root G k op)))
    (prefixProof : Derives Γ (programPrefix.rename (prefixSlots n F G))) :
    Derives Γ (norEvaluation.rename (evaluationSlots w child child parent)) := by
  let law := (programCode.rename (codeSlots w child n F k)).imp
    ((programCode.rename (codeSlots w parent len G root)).imp
      (((programInstruction 2).rename (codeSlots k root G k op)).imp
        ((programPrefix.rename (prefixSlots n F G)).imp (norEvaluation.rename (evaluationSlots w child child parent)))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v hBefore hAfter hInstruction hPrefix
    rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at hBefore hAfter hInstruction
    rw [DefinableMinimaChoice.realize_rename, prefixSlots_comp] at hPrefix
    rw [DefinableMinimaChoice.realize_rename, evaluationSlots_comp]
    have childCode := (program_code_realizes hM (v w) (v child) (v n) (v F) (v k)).mp hBefore
    have parentCode := (program_code_realizes hM (v w) (v parent) (v len) (v G) (v root)).mp hAfter
    have instr := (instruction_realizes hM 2 (v k) (v root) (v G) (v k) (v op)).mp hInstruction
    exact nor_program_evaluation_at hM childCode childCode parentCode instr.1 instr.2
      ((program_prefix_realizes hM (v n) (v F) (v G)).mp hPrefix)
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE (.impE (.impE (.impE proof before) after) instruction) prefixProof

private def binaryResultAt {m : Nat} (kind : Fin 4) (w x y n F a len G k : Fin m) : Formula m :=
  (programCode.rename (codeSlots w a len G k)).conj
    ((programPrefix.rename (prefixSlots n F G)).conj
      ((binaryEvaluation kind).rename (evaluationSlots w x y a)))

private theorem binaryResultAt_rename {m l : Nat} (kind : Fin 4) (w x y n F a len G k : Fin m)
    (r : Fin m → Fin l) :
    (binaryResultAt kind w x y n F a len G k).rename r =
      binaryResultAt kind (r w) (r x) (r y) (r n) (r F) (r a) (r len) (r G) (r k) := by
  simp only [binaryResultAt, Source.Formula.rename, rename_comp, codeSlots_comp, prefixSlots_comp, evaluationSlots_comp]

def binaryProgram (kind : Fin 4) : Formula 7 :=
  existsMany 4 (binaryResultAt kind (old 4 0) (old 4 1) (old 4 2) (old 4 3) (old 4 4)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

def binarySlots {V : Type} (w x y n F i j : V) : Fin 7 → V :=
  Fin.cases w (Fin.cases x (Fin.cases y (Fin.cases n (Fin.cases F (Fin.cases i (fun _ => j))))))

theorem binarySlots_comp {V W : Type} (r : V → W) (w x y n F i j : V) :
    (fun k => r (binarySlots w x y n F i j k)) = binarySlots (r w) (r x) (r y) (r n) (r F) (r i) (r j) := by
  funext k
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))))) k <;> rfl

theorem binary_program_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (kind : Fin 4) (w x y n F i j : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (binarySlots w x y n F i j) (binaryProgram kind) ↔
      ∃ a len G k, Sformula_d I w a len G k ∧
        (∀ t v, N.mem t n → (N.PairMember I t v G ↔ N.PairMember I t v F)) ∧
        ∀ U R c f, Smdl_d I c U R →
          N.IsSetFunctionFromTo I f w U →
          (Satisfies_d I w c a f ↔ binaryTruth kind (Satisfies_d I w c x f) (Satisfies_d I w c y f)) := by
  let N := Project.FirstOrderSemantics.reduct M
  change (∃ a len G k, Formula.Realize N.mem
    (Fin.lastCases k (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a (binarySlots w x y n F i j)))))
    (binaryResultAt kind (old 4 0) (old 4 1) (old 4 2) (old 4 3) (old 4 4)
      (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))) ↔ _
  refine exists_congr fun a => exists_congr fun len => exists_congr fun G => exists_congr fun k => ?_
  let v : Fin 11 → N.Domain :=
    Fin.lastCases k (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a (binarySlots w x y n F i j))))
  change (Formula.Realize N.mem v (programCode.rename (codeSlots (old 4 0) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))) ∧
    Formula.Realize N.mem v (programPrefix.rename (prefixSlots (old 4 3) (old 4 4) (slot 4 2))) ∧
    Formula.Realize N.mem v ((binaryEvaluation kind).rename (evaluationSlots (old 4 0) (old 4 1) (old 4 2) (slot 4 0)))) ↔ _
  simp only [DefinableMinimaChoice.realize_rename, codeSlots_comp, prefixSlots_comp, evaluationSlots_comp]
  exact and_congr (program_code_realizes hM w a len G k)
    (and_congr (program_prefix_realizes hM n F G) (binary_evaluation_realizes hM kind w x y a))

/-- Open the binary parent record on a single choice of code and table. -/
theorem with_binary_program {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w x y n F i j : Fin m)
    (packed : Derives Γ ((binaryProgram kind).rename (binarySlots w x y n F i j))) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a len G k : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (programCode.rename (codeSlots (r w) a len G k)) →
      Derives Δ (programPrefix.rename (prefixSlots (r n) (r F) G)) →
      Derives Δ ((binaryEvaluation kind).rename (evaluationSlots (r w) (r x) (r y) a)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let args := binarySlots w x y n F i j
  have w0 : args 0 = w := rfl
  have x1 : args 1 = x := rfl
  have y2 : args 2 = y := rfl
  have n3 : args 3 = n := rfl
  have f4 : args 4 = F := rfl
  have opened := packed
  change Derives Γ ((binaryProgram kind).rename args) at opened
  simp only [binaryProgram, existsMany_rename, binaryResultAt_rename, lift_old, lift_slot, w0, x1, y2, n3, f4]
    at opened
  refine NativeProofQuotation.eliminate_objects hZ 4
    (fun r v => binaryResultAt kind (r w) (r x) (r y) (r n) (r F) (v 0) (v 1) (v 2) (v 3))
    opened out ?_
  intro l Δ r v zf move cert
  exact use r (v 0) (v 1) (v 2) (v 3) zf move
    (.conjL cert) (.conjL (.conjR cert)) (.conjR (.conjR cert))

def atomAppendLaw (equality : Bool) : Formula 7 :=
  (omega 0).imp ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp
    ((programCode.rename (codeSlots 0 3 4 5 6)).imp
      ((appendedAtom equality).rename (codeSlots 0 1 4 5 2)))))

private theorem append_atom_kernel (equality : Bool) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (atomAppendLaw equality).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v hw hi hj previous
  have ω := source_omega hM v 0 hw
  rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at previous ⊢
  have code := (program_code_realizes hM (v 0) (v 3) (v 4) (v 5) (v 6)).mp previous
  obtain ⟨op, instruction⟩ := sop_exists_l I (ZF.modelsKP zf) (if equality then 1 else 0) (v 1) (v 2)
  have node : Sfm_node_d I (v 0) (v 4) op := by
    cases equality
    · exact Or.inl ⟨v 1, v 2, instruction, hi, hj⟩
    · exact Or.inr (Or.inl ⟨v 1, v 2, instruction, hi, hj⟩)
  obtain ⟨len, G, built, edge⟩ := sfm_node_build_l I zf ω code.2.1 node
  obtain ⟨a, pair⟩ := I.total G (v 4)
  apply (appended_realizes hM (if equality then 1 else 0) (v 0) (v 1) (v 4) (v 5) (v 2)).mpr
  exact ⟨a, len, G, op, ⟨pair, built.program, built.root⟩, edge, instruction,
    fun t r ht => ⟨fun h => (built.cut.2 t r).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t r).mp h).2⟩⟩

private theorem append_atom_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (w i j a n F k : Fin m) (hw : Derives Γ (omega w))
    (hi : Derives Γ (.mem i w)) (hj : Derives Γ (.mem j w))
    (code : Derives Γ (programCode.rename (codeSlots w a n F k))) :
    Derives Γ ((appendedAtom equality).rename (codeSlots w i n F j)) := by
  let args := binarySlots w i j a n F k
  have w0 : args 0 = w := rfl
  have i1 : args 1 = i := rfl
  have j2 : args 2 = j := rfl
  have a3 : args 3 = a := rfl
  have n4 : args 4 = n := rfl
  have f5 : args 5 = F := rfl
  have k6 : args 6 = k := rfl
  have rule := specialize_native hZ w (atomAppendLaw equality) args (append_atom_kernel equality)
  simp only [atomAppendLaw, Source.Formula.rename, omega_rename, rename_comp, codeSlots_comp,
    w0, i1, j2, a3, n4, f5, k6] at rule
  exact .impE (.impE (.impE (.impE rule hw) hi) hj) code

private def sequentialSlots {V : Type} (w x y n F i len G j : V) : Fin 9 → V :=
  Fin.cases w (Fin.cases x (Fin.cases y (Fin.cases n (Fin.cases F
    (Fin.cases i (Fin.cases len (Fin.cases G (fun _ => j))))))))

def binaryLaw (kind : Fin 4) : Formula 9 :=
  (omega 0).imp ((programCode.rename (codeSlots 0 1 3 4 5)).imp
    ((programCode.rename (codeSlots 0 2 6 7 8)).imp
      ((programPrefix.rename (prefixSlots 3 4 7)).imp
        ((binaryProgram kind).rename (binarySlots 0 1 2 6 7 5 8)))))

private theorem binary_kernel (kind : Fin 4) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (binaryLaw kind).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v hw p q preserved
  have ω := source_omega hM v 0 hw
  rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at p q
  rw [DefinableMinimaChoice.realize_rename, prefixSlots_comp] at preserved
  have left := (program_code_realizes hM (v 0) (v 1) (v 3) (v 4) (v 5)).mp p
  have right := (program_code_realizes hM (v 0) (v 2) (v 6) (v 7) (v 8)).mp q
  have rows := (program_prefix_realizes hM (v 3) (v 4) (v 7)).mp preserved
  have cut := table_restriction left.2.1 rows
  have leftRoot := sfm_prefix_subset_l I left.2.1 right.2.1 cut (v 5) left.2.2
  have construct : ∃ len G k, Sbuild_d I (v 0) (v 6) (v 7) len G k ∧
      ∀ U R E f, N.mem f E →
        (Ssat_d I U R E G len k f ↔ binaryTruth kind
          (Ssat_d I U R E (v 7) (v 6) (v 5) f) (Ssat_d I U R E (v 7) (v 6) (v 8) f)) := by
    rcases binary_kinds kind with rfl | rfl | rfl | rfl
    · exact sfm_and_l I zf ω right.2.1 leftRoot right.2.2
    · exact sfm_or_l I zf ω right.2.1 leftRoot right.2.2
    · exact sfm_imp_l I zf ω right.2.1 leftRoot right.2.2
    · exact sfm_iff_l I zf ω right.2.1 leftRoot right.2.2
  obtain ⟨len, G, k, built, law⟩ := construct
  obtain ⟨a, pair⟩ := I.total G k
  have valid : Sformula_d I (v 0) a len G k := ⟨pair, built.program, built.root⟩
  rw [DefinableMinimaChoice.realize_rename, binarySlots_comp]
  apply (binary_program_realizes hM kind (v 0) (v 1) (v 2) (v 6) (v 7) (v 5) (v 8)).mpr
  refine ⟨a, len, G, k, valid, fun t r ht =>
    ⟨fun h => (built.cut.2 t r).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t r).mp h).2⟩, ?_⟩
  intro U R c f model assignment
  obtain ⟨E, space, _⟩ := senv_space_l I zf (v 0) model.2.1
  refine (satisfies_decode_l I zf.1 model valid space).trans ((law U R E f ((space f).mpr assignment)).trans ?_)
  exact binary_truth_congr kind
    ((ssat_prefix_l I zf left.2.1 right.2.1 cut left.2.2 f).symm.trans
      (satisfies_decode_l I zf.1 model left space (f := f)).symm)
    (satisfies_decode_l I zf.1 model right space (f := f)).symm

private theorem binary_program_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w x y n F i len G j : Fin m) (hw : Derives Γ (omega w))
    (hx : Derives Γ (programCode.rename (codeSlots w x n F i)))
    (hy : Derives Γ (programCode.rename (codeSlots w y len G j)))
    (preserved : Derives Γ (programPrefix.rename (prefixSlots n F G))) :
    Derives Γ ((binaryProgram kind).rename (binarySlots w x y len G i j)) := by
  let args := sequentialSlots w x y n F i len G j
  have w0 : args 0 = w := rfl
  have x1 : args 1 = x := rfl
  have y2 : args 2 = y := rfl
  have n3 : args 3 = n := rfl
  have f4 : args 4 = F := rfl
  have i5 : args 5 = i := rfl
  have len6 : args 6 = len := rfl
  have g7 : args 7 = G := rfl
  have j8 : args 8 = j := rfl
  have rule := specialize_native hZ w (binaryLaw kind) args (binary_kernel kind)
  simp only [binaryLaw, Source.Formula.rename, omega_rename, rename_comp, codeSlots_comp, binarySlots_comp,
    prefixSlots_comp, w0, x1, y2, n3, f4, i5, len6, g7, j8] at rule
  exact .impE (.impE (.impE (.impE rule hw) hx) hy) preserved

/-- The sequential binary case returns the same parent program together with
preservation of both child tables and its pointwise evaluation law. -/
def BinaryProgramAssembly {m} (Γ : Context m) (kind : Fin 4) (w : Fin m) : Prop :=
  ∀ a b n F i len G j : Fin m,
    Derives Γ (programCode.rename (codeSlots w a n F i)) →
    Derives Γ (programCode.rename (codeSlots w b len G j)) →
    Derives Γ (programPrefix.rename (prefixSlots n F G)) →
    ∀ out : Formula m,
      (∀ {l} {Δ : Context l} (r : Fin m → Fin l) (parent endLength H root : Fin l),
        ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
        Derives Δ (programCode.rename (codeSlots (r w) parent endLength H root)) →
        Derives Δ (programPrefix.rename (prefixSlots (r n) (r F) H)) →
        Derives Δ (programPrefix.rename (prefixSlots (r len) (r G) H)) →
        Derives Δ ((binaryEvaluation kind).rename (evaluationSlots (r w) (r a) (r b) parent)) →
        Derives Δ (out.rename r)) →
      Derives Γ out

theorem binary_program_assembly {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w : Fin m) (hw : Derives Γ (omega w)) :
    BinaryProgramAssembly Γ kind w := by
  intro a b n F i len G j hx hy kept out use
  refine with_binary_program hZ kind w a b len G i j
    (binary_program_source hZ kind w a b n F i len G j hw hx hy kept) out ?_
  intro l Δ r parent endLength H root zf move code extended evaluation
  have first : Derives Δ (programCode.rename (codeSlots (r w) (r a) (r n) (r F) (r i))) := by
    simpa only [rename_comp, codeSlots_comp] using move hx
  have second : Derives Δ (programCode.rename (codeSlots (r w) (r b) (r len) (r G) (r j))) := by
    simpa only [rename_comp, codeSlots_comp] using move hy
  have original : Derives Δ (programPrefix.rename (prefixSlots (r n) (r F) (r G))) := by
    simpa only [rename_comp, prefixSlots_comp] using move kept
  have combined := program_prefix_trans zf (r w) (r a) (r n) (r F) (r i) (r b) (r len) (r G) (r j) H
    first second original extended
  exact use r parent endLength H root zf move code combined extended evaluation

private def constantValue {n : Nat} (truth : Bool) : Project.Formula 1 n := if truth then .truth else .falsum

private theorem constant_value_realizes {N : SetTheory.Structure.{0}} {n : Nat}
    (env : SetTheory.Env N n) (truth : Bool) :
    Project.Formula.satisfies env (constantValue truth) ↔ if truth then True else False := by
  cases truth
  · exact Project.Formula.satisfies_falsum_iff env
  · exact Project.Formula.satisfies_truth_iff env

private def constantEvaluationRow (truth : Bool) : Project.Formula 1 2 :=
  let model : Project.Formula 1 6 := smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 1) (.bound 3) (.bound 2)
  let assignment : Project.Formula 1 6 := Project.Formula.isFunctionFromTo PureKuratowskiProject.convention
    (.bound 0) (.bound 5) (.bound 3)
  let value : Project.Formula 1 6 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 5) (.bound 1) (.bound 4) (.bound 0)
  .forallE (.forallE (.forallE (.forallE (.imp (model.conj assignment) (value.iff (constantValue truth))))))

private theorem constant_evaluation_closed (truth : Bool) : (constantEvaluationRow truth).FreeClosed := by
  cases truth <;> simp -implicitDefEqProofs [constantEvaluationRow, constantValue, Definitional.Formula.FreeClosed,
    Project.Formula.isFunctionFromTo]

def constantEvaluation (truth : Bool) : Formula 2 :=
  ProjectDecode.reverse (constantEvaluationRow truth) (constant_evaluation_closed truth)

def constantSlots {V : Type} (w a : V) : Fin 2 → V := Fin.cases w (fun _ => a)

theorem constantSlots_comp {V W : Type} (r : V → W) (w a : V) :
    (fun j => r (constantSlots w a j)) = constantSlots (r w) (r a) := by
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem constant_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (truth : Bool) (w a : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (constantSlots w a) (constantEvaluation truth) ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c a f ↔ if truth then True else False) := by
  intro N I
  have ext := ModelTransfer.extensionality hM
  unfold constantEvaluation
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev (constantEvaluationRow truth) (constant_evaluation_closed truth)
    (constantSlots w a) (fun _ => w)).trans ?_
  simp only [constantEvaluationRow, constant_value_realizes,
    Project.Formula.satisfies_forall_iff, Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I ext, smdl_sat_l I, satisfies_sat_l I ext,
    Project.Term.eval_bound, and_imp]
  rfl

/-- The nullary root, the retained instruction rows, and its evaluation. -/
def constantResultAt {m : Nat} (truth : Bool) (w n F a len G k : Fin m) : Formula m :=
  (programCode.rename (codeSlots w a len G k)).conj
    ((programPrefix.rename (prefixSlots n F G)).conj
      ((constantEvaluation truth).rename (constantSlots w a)))

attribute [local irreducible] programCode programPrefix constantEvaluation in
private theorem constant_result_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat} (v : Fin m → M.Carrier .set)
    (truth : Bool) (w n F a len G k : Fin m) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem v (constantResultAt truth w n F a len G k) ↔
      Sformula_d I (v w) (v a) (v len) (v G) (v k) ∧
      (∀ t x, N.mem t (v n) → (N.PairMember I t x (v G) ↔ N.PairMember I t x (v F))) ∧
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f (v w) U →
        (Satisfies_d I (v w) c (v a) f ↔ if truth then True else False) := by
  intro N I
  unfold constantResultAt
  change (Formula.Realize N.mem v (programCode.rename (codeSlots w a len G k)) ∧
    Formula.Realize N.mem v (programPrefix.rename (prefixSlots n F G)) ∧
    Formula.Realize N.mem v ((constantEvaluation truth).rename (constantSlots w a))) ↔ _
  simp only [DefinableMinimaChoice.realize_rename, codeSlots_comp, prefixSlots_comp, constantSlots_comp]
  exact and_congr (program_code_realizes hM (v w) (v a) (v len) (v G) (v k))
    (and_congr (program_prefix_realizes hM (v n) (v F) (v G)) (constant_evaluation_realizes hM truth (v w) (v a)))

def constantExtension {m : Nat} (truth : Bool) (w n F : Fin m) : Formula m :=
  existsMany 4 (constantResultAt truth (old 4 w) (old 4 n) (old 4 F)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

private def constantProgramLaw {m : Nat} (truth : Bool) (w seed n F k : Fin m) : Formula m :=
  (omega w).imp ((programCode.rename (codeSlots w seed n F k)).imp (constantExtension truth w n F))

private theorem constant_program_kernel {m : Nat} (truth : Bool) (w seed n F k : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (constantProgramLaw truth w seed n F k).close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    have zf := ModelTransfer.project_models_iff.mp hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v ow previous
    have ω := source_omega hM v w ow
    rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at previous
    have input := (program_code_realizes hM (v w) (v seed) (v n) (v F) (v k)).mp previous
    obtain ⟨m₁, F₁, k₁, self, atSelf⟩ := sfm_imp_l I zf ω input.2.1 input.2.2 input.2.2
    have top U R E f (hf : N.mem f E) : Ssat_d I U R E F₁ m₁ k₁ f :=
      (atSelf U R E f hf).mpr id
    have output : ∃ len G r, Sbuild_d I (v w) (v n) (v F) len G r ∧
        ∀ U R E f, N.mem f E → (Ssat_d I U R E G len r f ↔ if truth then True else False) := by
      cases truth
      · obtain ⟨len, G, r, neg, atNeg⟩ := sfm_neg_l I zf ω self.program self.root
        exact ⟨len, G, r, self.comp I neg, fun U R E f hf =>
          (atNeg U R E f hf).trans ⟨fun h => h (top U R E f hf), False.elim⟩⟩
      · exact ⟨m₁, F₁, k₁, self, fun U R E f hf => ⟨fun _ => trivial, fun _ => top U R E f hf⟩⟩
    obtain ⟨len, G, r, built, evaluate⟩ := output
    obtain ⟨a, pair⟩ := I.total G r
    have valid : Sformula_d I (v w) a len G r := ⟨pair, built.program, built.root⟩
    let vals : Fin (m+4) → N.Domain := Fin.lastCases r (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a v)))
    have oldValue (j : Fin m) : vals (old 4 j) = v j := by simp only [vals, old, Fin.lastCases_castSucc]
    have value0 : vals (slot 4 0) = a := by
      change vals (Fin.last m).castSucc.castSucc.castSucc = a
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value1 : vals (slot 4 1) = len := by
      change vals (Fin.last (m+1)).castSucc.castSucc = len
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value2 : vals (slot 4 2) = G := by
      change vals (Fin.last (m+2)).castSucc = G
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value3 : vals (slot 4 3) = r := by
      change vals (Fin.last (m+3)) = r
      simp only [vals, Fin.lastCases_last]
    refine ⟨a, len, G, r, (constant_result_realizes hM vals truth (old 4 w) (old 4 n) (old 4 F)
      (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)).mpr ?_⟩
    simp only [oldValue, value0, value1, value2, value3]
    refine ⟨valid, fun t x ht =>
      ⟨fun h => (built.cut.2 t x).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t x).mp h).2⟩, ?_⟩
    intro U R c f model assignment
    obtain ⟨E, space, _⟩ := senv_space_l I zf (v w) model.2.1
    exact (satisfies_decode_l I zf.1 model valid space).trans (evaluate U R E f ((space f).mpr assignment))
private theorem constant_program_source {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (truth : Bool) (w seed n F k : Fin m) (hw : Derives Γ (omega w))
    (body : Derives Γ (programCode.rename (codeSlots w seed n F k))) :
    Derives Γ (constantExtension truth w n F) := by
  let law := constantProgramLaw truth w seed n F k
  have proof := of_eq (Reverse.source_rename_id law)
    (specialize_native hZ w law id (constant_program_kernel truth w seed n F k))
  exact .impE (.impE proof hw) body

private def forallEvaluationRow : Project.Formula 1 4 :=
  let model : Project.Formula 1 8 := smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 1) (.bound 3) (.bound 2)
  let input : Project.Formula 1 8 := Project.Formula.isFunctionFromTo PureKuratowskiProject.convention
    .newest (.bound 7) (.bound 3)
  let parent : Project.Formula 1 8 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 7) (.bound 1) (.bound 4) .newest
  let updated : Project.Formula 1 10 := senv_update_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 2) (.bound 7) (.bound 1) .newest
  let child : Project.Formula 1 10 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 9) (.bound 3) (.bound 8) .newest
  let result : Project.Formula 1 8 :=
    .forallE (.forallE (.imp (.mem (.bound 1) (.bound 5)) (.imp updated child)))
  .forallE (.forallE (.forallE (.forallE (.imp (model.conj input) (.iff parent result)))))

private theorem forall_evaluation_row_closed : forallEvaluationRow.FreeClosed := by
  simp -implicitDefEqProofs [forallEvaluationRow, Definitional.Formula.FreeClosed, Project.Formula.isFunctionFromTo]

def forallEvaluation : Formula 4 := ProjectDecode.reverse forallEvaluationRow forall_evaluation_row_closed

theorem forall_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (w child i parent : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (existsEvalSlots w child i parent) forallEvaluation ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c parent f ↔
          ∀ x g, N.mem x U → Senv_update_d I f i x g → Satisfies_d I w c child g) := by
  let I := KuratowskiZF.interpretation hM
  have ext := ModelTransfer.extensionality hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ forall_evaluation_row_closed
    (existsEvalSlots w child i parent) (fun _ => w)).trans ?_
  simp only [forallEvaluationRow, Project.Formula.satisfies_forall_iff, Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I ext, smdl_sat_l I, satisfies_sat_l I ext, senv_update_sat_l I ext,
    Project.Term.eval_bound, Definitional.Term.eval_newest, and_imp]
  rfl

/-- Build the universal root as NOR, exists, and NOR. The scope changes
only at the existential instruction, using the same slot as the source. -/
private theorem append_forall_at {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {w i a n F k : M.Carrier .set} :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    N.IsOmega w → N.mem i w → Sformula_d I w a n F k →
    ∃ p len G r, Sformula_d I w p len G r ∧
      (∀ t x, N.mem t n → (N.PairMember I t x G ↔ N.PairMember I t x F)) ∧
      Formula.Realize N.mem (existsEvalSlots w a i p) forallEvaluation := by
  classical
  intro N I omega slot body
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨n₁, F₁, k₁, negated, atNeg⟩ := sfm_neg_l I zf omega body.2.1 body.2.2
  obtain ⟨op, opcode⟩ := sop_exists_l I (ZF.modelsKP zf) 3 i k₁
  obtain ⟨n₂, F₂, existsNeg, edge⟩ := sfm_node_build_l I zf omega negated.program
    (Or.inr (Or.inr (Or.inr ⟨i, k₁, opcode, slot, negated.root⟩)))
  obtain ⟨len, G, r, outer, atOuter⟩ := sfm_neg_l I zf omega existsNeg.program existsNeg.root
  have built := (negated.comp I existsNeg).comp I outer
  obtain ⟨p, pair⟩ := I.total G r
  have valid : Sformula_d I w p len G r := ⟨pair, built.program, built.root⟩
  refine ⟨p, len, G, r, valid, (fun t x ht =>
    ⟨fun h => (built.cut.2 t x).mpr ⟨ht, h⟩, fun h => ((built.cut.2 t x).mp h).2⟩), ?_⟩
  apply (forall_evaluation_realizes hM w a i p).mpr
  intro U R c f model input
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  have hf := (space f).mpr input
  obtain ⟨H, table⟩ := seval_exists_l I zf U R E F₂ existsNeg.program.2.1.1
  have atExists : Ssat_d I U R E F₂ n₂ n₁ f ↔
      ∃ x g, N.mem x U ∧ Senv_update_d I f i x g ∧ ¬ Satisfies_d I w c a g := by
    refine (ssat_exists_l I zf existsNeg.program table edge opcode hf).trans ?_
    exact exists_congr fun x => exists_congr fun g => and_congr_right fun hx => and_congr_right fun update =>
      (existsNeg.sat_l I zf negated.program negated.root U R E g).symm.trans
        ((atNeg U R E g ((space g).mpr (update.function_l I input slot hx))).trans
          (not_congr (satisfies_decode_l I zf.1 model body space).symm))
  refine (satisfies_decode_l I zf.1 model valid space).trans ((atOuter U R E f hf).trans
    ((not_congr atExists).trans ?_))
  exact ⟨fun no x g hx update => Classical.byContradiction (fun h => no ⟨x, g, hx, update, h⟩),
    fun yes ⟨x, g, hx, update, no⟩ => no (yes x g hx update)⟩

def forallResultAt {m : Nat} (w a i n F p len G r : Fin m) : Formula m :=
  (programCode.rename (codeSlots w p len G r)).conj
    ((programPrefix.rename (prefixSlots n F G)).conj
      (forallEvaluation.rename (existsEvalSlots w a i p)))

def forallExtension {m : Nat} (w a i n F : Fin m) : Formula m :=
  existsMany 4 (forallResultAt (old 4 w) (old 4 a) (old 4 i) (old 4 n) (old 4 F)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

def forallProgramStep {m : Nat} (w a i n F root : Fin m) : Formula m :=
  (omega w).imp ((Formula.mem i w).imp
    ((programCode.rename (codeSlots w a n F root)).imp (forallExtension w a i n F)))

attribute [local irreducible] programCode programPrefix forallEvaluation in
private theorem forall_result_intro {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat} (v : Fin m → M.Carrier .set)
    (w a i n F p len G r : Fin m) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Sformula_d I (v w) (v p) (v len) (v G) (v r) →
    (∀ t x, N.mem t (v n) → (N.PairMember I t x (v G) ↔ N.PairMember I t x (v F))) →
    Formula.Realize N.mem (existsEvalSlots (v w) (v a) (v i) (v p)) forallEvaluation →
    Formula.Realize N.mem v (forallResultAt w a i n F p len G r) := by
  intro N I code kept law
  change Formula.Realize N.mem v (programCode.rename (codeSlots w p len G r)) ∧
    Formula.Realize N.mem v (programPrefix.rename (prefixSlots n F G)) ∧
    Formula.Realize N.mem v (forallEvaluation.rename (existsEvalSlots w a i p))
  simp only [DefinableMinimaChoice.realize_rename, codeSlots_comp, prefixSlots_comp, existsEvalSlots_comp]
  exact ⟨(program_code_realizes hM _ _ _ _ _).mpr code, (program_prefix_realizes hM _ _ _).mpr kept, law⟩

private theorem forall_program_step_native {m : Nat} (w a i n F k : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (forallProgramStep w a i n F k).close) := by
  let law := forallProgramStep w a i n F k
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v ow slot previous
    have ω := source_omega hM v w ow
    rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at previous
    have input := (program_code_realizes hM (v w) (v a) (v n) (v F) (v k)).mp previous
    obtain ⟨p, len, G, r, code, kept, evaluate⟩ := append_forall_at hM ω slot input
    let vals : Fin (m+4) → N.Domain := Fin.lastCases r (Fin.lastCases G (Fin.lastCases len (Fin.lastCases p v)))
    have oldValue (j : Fin m) : vals (old 4 j) = v j := by simp only [vals, old, Fin.lastCases_castSucc]
    have value0 : vals (HornBinderSyntax.slot 4 0) = p := by
      change vals (Fin.last m).castSucc.castSucc.castSucc = p
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value1 : vals (HornBinderSyntax.slot 4 1) = len := by
      change vals (Fin.last (m+1)).castSucc.castSucc = len
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value2 : vals (HornBinderSyntax.slot 4 2) = G := by
      change vals (Fin.last (m+2)).castSucc = G
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value3 : vals (HornBinderSyntax.slot 4 3) = r := by
      change vals (Fin.last (m+3)) = r
      simp only [vals, Fin.lastCases_last]
    refine ⟨p, len, G, r, forall_result_intro hM vals (old 4 w) (old 4 a) (old 4 i) (old 4 n) (old 4 F)
      (HornBinderSyntax.slot 4 0) (HornBinderSyntax.slot 4 1) (HornBinderSyntax.slot 4 2) (HornBinderSyntax.slot 4 3) ?_ ?_ ?_⟩
    · simpa only [oldValue, value0, value1, value2, value3] using code
    · simpa only [oldValue, value2] using kept
    · simpa only [oldValue, value0] using evaluate
  exact cert

private theorem forall_program_source {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a i n F k : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (body : Derives Γ (programCode.rename (codeSlots w a n F k))) :
    Derives Γ (forallExtension w a i n F) := by
  let law := forallProgramStep w a i n F k
  have proof := of_eq (Reverse.source_rename_id law)
    (specialize_native hZ w law id (forall_program_step_native w a i n F k))
  exact .impE (.impE (.impE proof hw) hi) body

def ForallProgramAssembly {m : Nat} (Γ : Context m) (w i : Fin m) : Prop :=
  ∀ a n F k, Derives Γ (programCode.rename (codeSlots w a n F k)) → Derives Γ (forallExtension w a i n F)

private def subsetEvaluationRow : Project.Formula 1 5 :=
  let model : Project.Formula 1 9 := smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 1) (.bound 3) (.bound 2)
  let input : Project.Formula 1 9 := Project.Formula.isFunctionFromTo PureKuratowskiProject.convention
    .newest (.bound 8) (.bound 3)
  let sat : Project.Formula 1 9 := satisfies_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 8) (.bound 1) (.bound 4) .newest
  let updated : Project.Formula 1 11 := senv_update_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 2) (.bound 9) (.bound 1) .newest
  let edge (i j k : Fin 13) : Project.Formula 1 13 :=
    Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound i) (.bound j) (.bound k)
  let test : Project.Formula 1 11 := .forallE (.forallE
    (.imp ((edge 10 1 2).conj (edge 9 0 2)) (.imp (edge 3 1 6) (edge 3 0 6))))
  let result : Project.Formula 1 9 := .forallE (.forallE (.imp (.mem (.bound 1) (.bound 5)) (.imp updated test)))
  .forallE (.forallE (.forallE (.forallE (.imp (model.conj input) (.iff sat result)))))

private theorem subset_evaluation_closed : subsetEvaluationRow.FreeClosed := by
  simp -implicitDefEqProofs [subsetEvaluationRow, Definitional.Formula.FreeClosed,
    Project.Formula.isFunctionFromTo, Project.Formula.orderedPairMem]

def subsetEvaluation : Formula 5 := ProjectDecode.reverse subsetEvaluationRow subset_evaluation_closed

theorem subset_evaluation_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (w i p q a : M.Carrier .set) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Formula.Realize N.mem (codeSlots w i p q a) subsetEvaluation ↔
      ∀ U R c f, Smdl_d I c U R → N.IsSetFunctionFromTo I f w U →
        (Satisfies_d I w c a f ↔ ∀ u g, N.mem u U → Senv_update_d I f i u g →
          ∀ x y, N.PairMember I p x g → N.PairMember I q y g →
            N.PairMember I u x R → N.PairMember I u y R) := by
  let I := KuratowskiZF.interpretation hM
  have ext := ModelTransfer.extensionality hM
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ subset_evaluation_closed
    (codeSlots w i p q a) (fun _ => w)).trans ?_
  simp only [subsetEvaluationRow, Project.Formula.satisfies_forall_iff, Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff I ext, Project.Formula.satisfies_orderedPairMem_iff I,
    smdl_sat_l I, satisfies_sat_l I ext, senv_update_sat_l I ext, Project.Term.eval_bound,
    Definitional.Term.eval_newest, and_imp]
  rfl

private theorem append_subset_at {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {w i p q seed n F k : M.Carrier .set} :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    N.IsOmega w → N.mem i w → N.mem p w → N.mem q w → Sformula_d I w seed n F k →
    ∃ a len G r, Sformula_d I w a len G r ∧
      (∀ t x, N.mem t n → (N.PairMember I t x G ↔ N.PairMember I t x F)) ∧
      Formula.Realize N.mem (codeSlots w i p q a) subsetEvaluation := by
  intro N I omega hi hp hq initial
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨op₁, opcode₁⟩ := sop_exists_l I (ZF.modelsKP zf) 0 i p
  obtain ⟨n₁, F₁, left, edge₁⟩ := sfm_node_build_l I zf omega initial.2.1 (Or.inl ⟨i, p, opcode₁, hi, hp⟩)
  obtain ⟨op₂, opcode₂⟩ := sop_exists_l I (ZF.modelsKP zf) 0 i q
  obtain ⟨n₂, F₂, right, edge₂⟩ := sfm_node_build_l I zf omega left.program (Or.inl ⟨i, q, opcode₂, hi, hq⟩)
  obtain ⟨n₃, F₃, k₃, implication, atImp⟩ := sfm_imp_l I zf omega right.program (right.span n left.root) right.root
  have built := (left.comp I right).comp I implication
  obtain ⟨body, pair⟩ := I.total F₃ k₃
  have bodyCode : Sformula_d I w body n₃ F₃ k₃ := ⟨pair, built.program, built.root⟩
  obtain ⟨a, len, G, r, code, retained, evaluate⟩ := append_forall_at hM omega hi bodyCode
  refine ⟨a, len, G, r, code, (fun t x ht =>
    (retained t x (built.span t ht)).trans ⟨fun h => (built.cut.2 t x).mpr ⟨ht, h⟩,
      fun h => ((built.cut.2 t x).mp h).2⟩), ?_⟩
  apply (subset_evaluation_realizes hM w i p q a).mpr
  intro U R c f model input
  have atAll := (forall_evaluation_realizes hM w body i a).mp evaluate U R c f model input
  refine atAll.trans (forall_congr' fun u => forall_congr' fun g => imp_congr_right fun hu => imp_congr_right fun update => ?_)
  obtain ⟨E, space, _⟩ := senv_space_l I zf w model.2.1
  have assigned := update.function_l I input hi hu
  have hg := (space g).mpr assigned
  have read := (update.2 i u).mpr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨H₁, table₁⟩ := seval_exists_l I zf U R E F₁ left.program.2.1.1
  obtain ⟨H₂, table₂⟩ := seval_exists_l I zf U R E F₂ right.program.2.1.1
  have test x y (hx : N.PairMember I p x g) (hy : N.PairMember I q y g) :
      Satisfies_d I w c body g ↔ (N.PairMember I u x R → N.PairMember I u y R) :=
    (satisfies_decode_l I zf.1 model bodyCode space).trans ((atImp U R E g hg).trans (imp_congr
      ((right.sat_l I zf left.program left.root U R E g).symm.trans
        (ssat_rel_l I zf left.program table₁ edge₁ opcode₁ space hg read hx))
      (ssat_rel_l I zf right.program table₂ edge₂ opcode₂ space hg read hy)))
  refine ⟨fun sat x y hx hy => (test x y hx hy).mp sat, fun all => ?_⟩
  obtain ⟨x, _, hx⟩ := assigned.2.2 p hp
  obtain ⟨y, _, hy⟩ := assigned.2.2 q hq
  exact (test x y hx hy).mpr (all x y hx hy)

def subsetResultAt {m : Nat} (w i p q n F a len G r : Fin m) : Formula m :=
  (programCode.rename (codeSlots w a len G r)).conj
    ((programPrefix.rename (prefixSlots n F G)).conj (subsetEvaluation.rename (codeSlots w i p q a)))

def subsetExtension {m : Nat} (w i p q n F : Fin m) : Formula m :=
  existsMany 4 (subsetResultAt (old 4 w) (old 4 i) (old 4 p) (old 4 q) (old 4 n) (old 4 F)
    (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

attribute [local irreducible] programCode programPrefix subsetEvaluation in
private theorem subset_result_intro {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat} (v : Fin m → M.Carrier .set)
    (w i p q n F a len G r : Fin m) :
    let N := Project.FirstOrderSemantics.reduct M
    let I := KuratowskiZF.interpretation hM
    Sformula_d I (v w) (v a) (v len) (v G) (v r) →
    (∀ t x, N.mem t (v n) → (N.PairMember I t x (v G) ↔ N.PairMember I t x (v F))) →
    Formula.Realize N.mem (codeSlots (v w) (v i) (v p) (v q) (v a)) subsetEvaluation →
    Formula.Realize N.mem v (subsetResultAt w i p q n F a len G r) := by
  intro N I code kept law
  change Formula.Realize N.mem v (programCode.rename (codeSlots w a len G r)) ∧
    Formula.Realize N.mem v (programPrefix.rename (prefixSlots n F G)) ∧
      Formula.Realize N.mem v (subsetEvaluation.rename (codeSlots w i p q a))
  simp only [DefinableMinimaChoice.realize_rename, codeSlots_comp, prefixSlots_comp]
  exact ⟨(program_code_realizes hM _ _ _ _ _).mpr code, (program_prefix_realizes hM _ _ _).mpr kept, law⟩

private def subsetProgramLaw {m : Nat} (w i p q seed n F k : Fin m) : Formula m :=
  (omega w).imp ((Formula.mem i w).imp ((Formula.mem p w).imp ((Formula.mem q w).imp
    ((programCode.rename (codeSlots w seed n F k)).imp (subsetExtension w i p q n F)))))

private theorem subset_program_kernel {m : Nat} (w i p q seed n F k : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (subsetProgramLaw w i p q seed n F k).close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v ow bi bp bq previous
    have ω := source_omega hM v w ow
    rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at previous
    have input := (program_code_realizes hM (v w) (v seed) (v n) (v F) (v k)).mp previous
    obtain ⟨a, len, G, r, code, kept, evaluate⟩ := append_subset_at hM ω bi bp bq input
    let vals : Fin (m+4) → N.Domain := Fin.lastCases r (Fin.lastCases G (Fin.lastCases len (Fin.lastCases a v)))
    have oldValue (j : Fin m) : vals (old 4 j) = v j := by simp only [vals, old, Fin.lastCases_castSucc]
    have value0 : vals (slot 4 0) = a := by
      change vals (Fin.last m).castSucc.castSucc.castSucc = a
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value1 : vals (slot 4 1) = len := by
      change vals (Fin.last (m+1)).castSucc.castSucc = len
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value2 : vals (slot 4 2) = G := by
      change vals (Fin.last (m+2)).castSucc = G
      simp only [vals, Fin.lastCases_castSucc, Fin.lastCases_last]
    have value3 : vals (slot 4 3) = r := by
      change vals (Fin.last (m+3)) = r
      simp only [vals, Fin.lastCases_last]
    refine ⟨a, len, G, r, subset_result_intro hM vals (old 4 w) (old 4 i) (old 4 p) (old 4 q)
      (old 4 n) (old 4 F) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) ?_ ?_ ?_⟩
    · simpa only [oldValue, value0, value1, value2, value3] using code
    · simpa only [oldValue, value2] using kept
    · simpa only [oldValue, value0] using evaluate
private theorem subset_program_source {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i p q seed n F k : Fin m) (hw : Derives Γ (omega w))
    (hi : Derives Γ (.mem i w)) (hp : Derives Γ (.mem p w)) (hq : Derives Γ (.mem q w))
    (body : Derives Γ (programCode.rename (codeSlots w seed n F k))) :
    Derives Γ (subsetExtension w i p q n F) := by
  let law := subsetProgramLaw w i p q seed n F k
  have proof := of_eq (Reverse.source_rename_id law)
    (specialize_native hZ w law id (subset_program_kernel w i p q seed n F k))
  exact .impE (.impE (.impE (.impE (.impE proof hw) hi) hp) hq) body

end DonorBinder

section SourceBinder
open PPAC.Migration.Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ProjectCompilerRecursiveSyntax (codeMatrix parameters)
open NaturalAdditionSyntax (sum sum_rename)

/-- The genuine Project constant output and its donor instruction extension. -/
theorem compiled_constant_program {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (truth : Bool) (w n b f root seed len F k : Fin m) (hw : Derives Γ (omega w))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (parsed : Derives Γ (SyntaxAtomSyntax.nullary truth w b f n))
    (program : Derives Γ (programCode.rename (codeSlots w seed len F k))) :
    Derives Γ ((Formula.equal n root).conj (constantExtension truth w len F)) := by
  have original := ProjectCompilerBase.constant_compiled hZ truth w n b hw (.conjL (.conjL parsed)) (.conjR parsed)
  exact .conjI (ProjectCompilerUnique.unique_outputs hZ w n b n root hw original actual)
    (constant_program_source hZ truth w seed len F k hw program)

def boundReadAt {m} (w b f limit term j d p : Fin m) : Formula m :=
  (SyntaxVariableSyntax.code true w j term).conj ((Formula.mem j b).conj ((Formula.mem d w).conj
    ((successor d j).conj ((Formula.mem p w).conj ((NaturalAdditionBounds.below f p).conj
      ((Formula.mem p limit).conj (sum w p d limit)))))))

derive_rename boundReadAt {m l} (w b f limit term j d p) with r using
  [Source.Formula.rename, SyntaxVariableSyntax.code_rename, successor_rename, NaturalAdditionBounds.below_rename,
   sum_rename]

private theorem fresh_slot_from_sum {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z i limit p d : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (.mem i w)) (hp : Derives Γ (.mem p w))
    (adjacent : Derives Γ (successor limit i)) (hd : Derives Γ (successor d z))
    (read : Derives Γ (sum w p d limit)) : Derives Γ (.equal p i) := by
  have arithmetic := ZFContext.arithmetic zf
  have zNat := OmegaStructureAlgebra.zero_member w z arithmetic.base.extensionality hw hz
  have dNat := OmegaStructureAlgebra.successor_member w d z arithmetic.base.extensionality hw zNat hd
  have base := ZFArithmetic.add_zero zf w i z hw hi hz
  have named := ZFArithmetic.add_succ_backward zf w i z d i limit hw hi zNat hd base adjacent
  exact NaturalAdditionCancellation.cancel_right arithmetic w p i d limit (ZFContext.recAdd zf)
    (ZFContext.separation zf NaturalAdditionCancellation.matrix) hw hp hi dNat read named

theorem successor_le_depth {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w b j d : Fin m) (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w))
    (hd : Derives Γ (.mem d w)) (hj : Derives Γ (.mem j b)) (next : Derives Γ (successor d j)) :
    Derives Γ (NaturalAdditionBounds.below d b) := by
  apply Derives.disjE (NaturalOrderBasic.compare hZ w d b hw hd hb)
  · exact .disjL (.hyp (Or.inl rfl))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .disjR (.hyp (Or.inl rfl))
    · let Δ := Context.add (Formula.mem b d) (Context.add ((Formula.mem d b).disj (.mem b d)) Γ)
      have opposite : Derives Δ (NaturalAdditionBounds.below b j) :=
        NaturalOrderBasic.member_successor b j d (add (add next _) _) (.hyp (Or.inl rfl))
      exact .botE (NaturalOrderBasic.below_not_reverse (ZFContext.add (ZFContext.add hZ _) _)
        w b j (add (add hw _) _) (add (add hb _) _) opposite (add (add hj _) _))

/-- Read the actual bound variable of a Project atom. If its de Bruijn index
is j, the donor reads the position p with p+(j+1)=limit, in the
bound segment starting at f. All index witnesses are inside the theory. -/
theorem with_bound_read {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w b f limit term : Fin m) (hw : Derives Γ (omega w))
    (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem f w))
    (total : Derives Γ (sum w f b limit))
    (read : Derives Γ (SyntaxTermSyntax.branch true w b term)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (j d p : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) (r term) j d p) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r b)).conj (SyntaxVariableSyntax.code true (r w) (v 0) (r term))) read out ?_
  intro l Δ r v zf move decoded
  let j := v 0
  have ω := of_eq (omega_rename _ r) (move hw)
  have jNat := StructuralListTraceOrder.member_member zf (r w) j (r b) ω (move hb) (.conjL decoded)
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => (Formula.mem (v 0) (s (r w))).conj (successor (v 0) (s j)))
    (OriginalBinderStepSyntax.successor_exists (r w) j ω jNat) (out.rename r) ?_
  intro k Ξ s ds zf₁ lift next
  let d := ds 0
  let e := s ∘ r
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename e) :=
    of_eq (rename_comp P r s) (lift (move hP))
  have ω₁ := of_eq (omega_rename _ e) (pass hw)
  have le := successor_le_depth zf₁ (e w) (e b) (s j) d ω₁ (pass hb)
    (.conjL next) (lift (.conjL decoded)) (.conjR next)
  refine of_eq (rename_comp out r s).symm ?_
  refine NativeProofQuotation.eliminate_objects zf₁ 1
    (fun t v => NaturalDifferenceSyntax.witness (t (e w)) (t d) (t (e b)) (v 0))
    (NaturalDifference.exists_of_below zf₁ (e w) d (e b) ω₁ (.conjL next) (pass hb) le) (out.rename e) ?_
  intro h Ψ t tails zf₂ send difference
  let δ := tails 0
  let u := t ∘ e
  have forward {P : Formula m} (hP : Derives Γ P) : Derives Ψ (P.rename u) :=
    of_eq (rename_comp P e t) (send (pass hP))
  have ω₂ := of_eq (omega_rename _ u) (forward hw)
  refine of_eq (rename_comp out e t).symm ?_
  refine NativeProofQuotation.eliminate_objects zf₂ 1
    (fun a v => (Formula.mem (v 0) (a (u w))).conj (sum (a (u w)) (a (u f)) (a δ) (v 0)))
    (ZFArithmetic.add_exists zf₂ (u w) (u f) δ ω₂ (forward hf) (.conjL difference)) (out.rename u) ?_
  intro size Ω a ps zf₃ keep position
  let σ := a ∘ u
  let p := ps 0
  let D := a (t d)
  have carry {P : Formula m} (hP : Derives Γ P) : Derives Ω (P.rename σ) :=
    of_eq (rename_comp P u a) (keep (forward hP))
  have ω₃ := of_eq (omega_rename _ σ) (carry hw)
  have dNat : Derives Ω (.mem D (σ w)) := keep (send (.conjL next))
  have δNat := keep (.conjL difference)
  have dSum := of_eq (sum_rename _ _ _ _ a) (keep (.conjR difference))
  have δSum := ZFArithmetic.add_commute zf₃ (σ w) D (a δ) (σ b) ω₃ dNat δNat dSum
  have pSum := ZFArithmetic.add_unassociate zf₃ (σ w) (σ f) (a δ) p D (σ b) (σ limit)
    ω₃ (carry hf) δNat dNat (.conjR position) δSum (of_eq (sum_rename _ _ _ _ σ) (carry total))
  have succ := of_eq (by simp only [successor_rename]; rfl) (keep (send (.conjR next)))
  have nonzero : Derives Ω (empty D).neg := by
    apply Derives.impI
    exact .impE (empty_at D (a (t (s j))) (.hyp (Or.inl rfl)))
      (InsertLogic.new_member D _ _ (add succ _))
  have below := NaturalDifferencePositive.sum_positive zf₃ (σ w) p D (σ limit) ω₃ (.conjL position) dNat pSum nonzero
  have prefixBound := NaturalAdditionBounds.lower_bound (ZFContext.arithmetic zf₃) (σ w) (σ f) (a δ) p
    (ZFContext.recAdd zf₃) (ZFContext.separation zf₃ NaturalAdditionBounds.matrix) ω₃ (carry hf) δNat (.conjR position)
  have code := of_eq (by simp only [SyntaxVariableSyntax.code_rename]; rfl)
    (keep (send (lift (.conjR decoded))))
  have slot := Derives.conjI code (.conjI (keep (send (lift (.conjL decoded))))
    (.conjI dNat (.conjI succ (.conjI (.conjL position) (.conjI prefixBound (.conjI below pSum))))))
  have done := use σ (a (t (s j))) D p zf₃ carry slot
  exact of_eq (by simp only [rename_comp]; rfl) done

/-- Expose both donor reads of one actual Project atom in a shared context. -/
theorem with_binary_atom_reads {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 3) (w b f limit n : Fin m) (hw : Derives Γ (omega w))
    (hf : Derives Γ (.mem f w)) (layout : Derives Γ (sum w f b limit))
    (atom : Derives Γ (ProjectSourceAtomSyntax.binaryAtom kind w b n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y j d p k e q : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (ProjectAtomicSyntax.sourceAt kind (r w) (r b) x y (r n)) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) x j d p) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) y k e q) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 2
    (fun r v => ProjectAtomicSyntax.sourceAt kind (r w) (r b) (v 0) (v 1) (r n)) atom out ?_
  intro l Δ r v zf move fields
  refine with_bound_read zf (r w) (r b) (r f) (r limit) (v 0) (of_eq (omega_rename _ r) (move hw))
    (.conjL fields) (move hf) (of_eq (sum_rename _ _ _ _ r) (move layout)) (.conjL (.conjR fields)) (out.rename r) ?_
  intro s Ξ u j d p zf₁ keep left
  let e := u ∘ r
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename e) :=
    of_eq (rename_comp P r u) (keep (move hP))
  have opened := of_eq (ProjectAtomicSyntax.sourceAt_rename _ _ _ _ _ _ u) (keep fields)
  refine of_eq (rename_comp out r u).symm ?_
  refine with_bound_read zf₁ (e w) (e b) (e f) (e limit) (u (v 1)) (of_eq (omega_rename _ e) (pass hw))
    (.conjL opened) (pass hf) (of_eq (sum_rename _ _ _ _ e) (pass layout))
    (.conjL (.conjR (.conjR opened))) (out.rename e) ?_
  intro t Ω a k B q zf₂ carry right
  have fromΓ {P : Formula m} (hP : Derives Γ P) : Derives Ω (P.rename (a ∘ e)) :=
    of_eq (rename_comp P e a) (carry (pass hP))
  have both := use (a ∘ e) (a (u (v 0))) (a (u (v 1))) (a j) (a d) (a p) k B q zf₂ fromΓ
    (of_eq (ProjectAtomicSyntax.sourceAt_rename _ _ _ _ _ _ a) (carry opened))
    (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ a) (carry left)) right
  exact of_eq (rename_comp out e a).symm both

/-- Produce the donor root of the actual membership or equality atom.
The same positions can also append the atom to an earlier program, whose
instruction table is then retained. -/
theorem with_atom_program {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (w b f limit n : Fin m) (hw : Derives Γ (omega w))
    (hf : Derives Γ (.mem f w)) (layout : Derives Γ (sum w f b limit))
    (atom : Derives Γ (ProjectSourceAtomSyntax.binaryAtom (if equality then 1 else 0) w b n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y j d p k e q : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (ProjectAtomicSyntax.sourceAt (if equality then 1 else 0) (r w) (r b) x y (r n)) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) x j d p) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) y k e q) →
      Derives Δ ((atomProgram equality).rename (atomSlots (r w) p q)) →
      (∀ a len F oldRoot : Fin l,
        Derives Δ (programCode.rename (codeSlots (r w) a len F oldRoot)) →
        Derives Δ ((appendedAtom equality).rename (codeSlots (r w) p len F q))) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_binary_atom_reads hZ _ w b f limit n hw hf layout atom out ?_
  intro l Δ r x y j d p k e q zf move fields left right
  have ω := of_eq (omega_rename _ r) (move hw)
  have hp : Derives Δ (.mem p (r w)) := .conjL (.conjR (.conjR (.conjR (.conjR left))))
  have hq : Derives Δ (.mem q (r w)) := .conjL (.conjR (.conjR (.conjR (.conjR right))))
  exact use r x y j d p k e q zf move fields left right
    (atom_program_source zf equality (r w) p q ω hp hq)
    (fun a len F oldRoot => append_atom_source zf equality (r w) p q a len F oldRoot ω hp hq)

/-- The donor atom and both operand reads belong to the exact output of the
original Project compiler on this node. -/
theorem with_compiled_atom {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (w z b f limit n root : Fin m) (hw : Derives Γ (omega w))
    (hz : Derives Γ (empty z)) (hf : Derives Γ (.mem f w)) (layout : Derives Γ (sum w f b limit))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (atom : Derives Γ (ProjectSourceAtomSyntax.binaryAtom (if equality then 1 else 0) w b n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y j d p k e q : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (ProjectAtomicSyntax.compiled (if equality then 1 else 0) (r w) (r b) (r z) x y (r n) (r root)) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) x j d p) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r limit) y k e q) →
      Derives Δ ((atomProgram equality).rename (atomSlots (r w) p q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let kind : Fin 3 := if equality then 1 else 0
  refine with_atom_program hZ equality w b f limit n hw hf layout atom out ?_
  intro l Δ r x y j d p k e q zf move input left right donor _
  move_facts move with [hw => hw₁, hz => hz₁ : empty_rename]
  have result := ProjectAtomicExistence.result_exists zf kind (r w) (r b) (r z) x y hw₁ (.conjL input) hz₁
    (.conjL (.conjR input)) (.conjL (.conjR (.conjR input)))
  refine NativeProofQuotation.eliminate_objects zf 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (ProjectAtomicSyntax.result kind (s (r w)) (s (r b)) (s (r z)) (s x) (s y) (v 0))) result (out.rename r) ?_
  intro k₁ Ξ s v zf₁ step fields
  let t := s ∘ r
  have keep {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename t) :=
    of_eq (rename_comp P r s) (step (move hP))
  have omega' := of_eq (omega_rename _ t) (keep hw)
  have candidate : Derives Ξ (ProjectAtomicSyntax.compiled kind (t w) (t b) (t z) (s x) (s y) (t n) (v 0)) :=
    .conjI (of_eq (ProjectAtomicSyntax.sourceAt_rename _ _ _ _ _ _ s) (step input)) (.conjR fields)
  have produced := ProjectCompilerBase.atomic_compiled zf₁ kind (t w) (t b) (t z) (s x) (s y) (t n) (v 0)
    omega' (of_eq (empty_rename _ t) (keep hz)) candidate
  have same := ProjectCompilerUnique.unique_outputs zf₁ (t w) (t n) (t b) (v 0) (t root) omega' produced
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ t) (keep actual))
  let shape : Formula (k₁+1) := ProjectAtomicSyntax.compiled kind (t w).castSucc (t b).castSucc (t z).castSucc
    (s x).castSucc (s y).castSucc (t n).castSucc (Fin.last k₁)
  have shape_at (a : Fin k₁) : shape.instantiate a =
      ProjectAtomicSyntax.compiled kind (t w) (t b) (t z) (s x) (s y) (t n) a := by
    simp only [shape, Formula.instantiate, ProjectAtomicSyntax.compiled_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have reads : s ∘ atomSlots (r w) p q = atomSlots (t w) (s p) (s q) := by
    funext j
    refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  apply of_eq (rename_comp out r s).symm
  exact use t (s x) (s y) (s j) (s d) (s p) (s k) (s e) (s q) zf₁ keep
    (of_eq (shape_at (t root)) (.eqSubst shape same (of_eq (shape_at (v 0)).symm candidate)))
    (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ s) (step left))
    (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ s) (step right))
    (of_eq ((rename_comp (atomProgram equality) _ s).trans (congrArg (atomProgram equality).rename reads)) (step donor))

/-- Open the subset expansion at the actual Project output. The introduced
variable uses the first slot after the old scope, and both old operands
keep the positions computed from their source variable codes. -/
theorem with_compiled_subset {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f b n root i : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (.mem f w)) (layout : Derives Γ (sum w f b i))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (atom : Derives Γ (ProjectSourceAtomSyntax.binaryAtom 2 w b n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y j d p k e q canonical : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (ProjectAtomicSyntax.sourceAt 2 (r w) (r b) x y (r n)) →
      Derives Δ (.equal canonical (r root)) →
      Derives Δ (ProjectSubsetSyntax.expanded (r w) (r b) (r z) x y canonical) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r i) x j d p) →
      Derives Δ (boundReadAt (r w) (r b) (r f) (r i) y k e q) →
      (∀ seed len F k : Fin l, Derives Δ (programCode.rename (codeSlots (r w) seed len F k)) →
        Derives Δ (subsetExtension (r w) (r i) p q len F)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_binary_atom_reads hZ 2 w b f i n hw hf layout atom out ?_
  intro l Δ r x y j d p offset depth q zf move source readX readY
  move_facts move with [hw => ω, hz => zero : empty_rename]
  have expanded := ProjectSubsetExistence.exists_output zf (r w) (r b) (r z) x y ω
    (.conjL source) zero (.conjL (.conjR source)) (.conjL (.conjR (.conjR source)))
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => (Formula.mem (v 0) (s (r w))).conj
      (ProjectSubsetSyntax.expanded (s (r w)) (s (r b)) (s (r z)) (s x) (s y) (v 0))) expanded (out.rename r) ?_
  intro k Ξ s v zf' step result
  let e := s ∘ r
  have carry {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename e) :=
    of_eq (rename_comp P r s) (step (move hP))
  have ω' := of_eq (omega_rename _ e) (carry hw)
  have data := of_eq (ProjectAtomicSyntax.sourceAt_rename _ _ _ _ _ _ s) (step source)
  have produced := ProjectCompilerBase.atomic_compiled zf' 2 (e w) (e b) (e z) (s x) (s y) (e n) (v 0)
    ω' (of_eq (empty_rename _ e) (carry hz)) (.conjI data (.conjR result))
  have aligned := ProjectCompilerUnique.unique_outputs zf' (e w) (e n) (e b) (v 0) (e root) ω'
    produced (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (carry actual))
  have pos := of_eq (sum_rename _ _ _ _ e) (carry layout)
  have hi := ZFArithmetic.add_range zf' (e w) (e f) (e b) (e i) ω' (carry hf) pos
  have hp : Derives Ξ (.mem (s p) (e w)) := step (.conjL (.conjR (.conjR (.conjR (.conjR readX)))))
  have hq : Derives Ξ (.mem (s q) (e w)) := step (.conjL (.conjR (.conjR (.conjR (.conjR readY)))))
  exact of_eq (rename_comp out r s).symm (use e (s x) (s y) (s j) (s d) (s p) (s offset) (s depth) (s q) (v 0)
    zf' carry data aligned (.conjR result)
    (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ s) (step readX))
    (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ s) (step readY))
    (fun seed len F k => subset_program_source zf' (e w) (e i) (s p) (s q) seed len F k ω' hi hp hq))

private theorem with_binder_slot {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f b B : Fin m) (hw : Derives Γ (omega w)) (hf : Derives Γ (.mem f w))
    (hb : Derives Γ (.mem b w)) (next : Derives Γ (successor B b)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i limit : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (.mem i (r w)) → Derives Δ (sum (r w) (r f) (r b) i) →
      Derives Δ (sum (r w) (r f) (r B) limit) → Derives Δ (successor limit i) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  have hB := OmegaStructureAlgebra.successor_member w B b (ZFContext.arithmetic hZ).base.extensionality hw hb next
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r w)).conj (sum (r w) (r f) (r b) (v 0)))
    (ZFArithmetic.add_exists hZ w f b hw hf hb) out ?_
  intro l Δ r xs zf move start
  let i := xs 0
  have ω := of_eq (omega_rename w r) (move hw)
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => (Formula.mem (v 0) (s (r w))).conj (sum (s (r w)) (s (r f)) (s (r B)) (v 0)))
    (ZFArithmetic.add_exists zf (r w) (r f) (r B) ω (move hf) (move hB)) (out.rename r) ?_
  intro k Ξ s ys zf' step ending
  have keep {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename (s ∘ r)) :=
    of_eq (rename_comp P r s) (step (move hP))
  have slotSum := of_eq (sum_rename _ _ _ _ s) (step (.conjR start))
  have adjacent := ZFArithmetic.add_succ_forward zf' (s (r w)) (s (r f)) (s (r b))
    (s (r B)) (s i) (ys 0) (of_eq (omega_rename _ (s ∘ r)) (keep hw)) (keep hf) (keep hb)
    (of_eq (successor_rename _ _ (s ∘ r)) (keep next)) slotSum (.conjR ending)
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) (s i) (ys 0) zf' keep (step (.conjL start)) slotSum (.conjR ending) adjacent)

private theorem original_unary_root {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (tag : Nat) (advance : Bool)
    (legal : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w z n b x child root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (raw : Derives Γ (SyntaxLogicalSyntax.singleCode tag w x n))
    (query : Derives Γ (ProjectCompilerCaseSyntax.check advance codeMatrix (parameters w) n x b child)) :
    Derives Γ (SyntaxLogicalSyntax.singleCode tag w child root) := by
  have input : Derives Γ (SyntaxForestSyntax.inputs 1 w (fun _ => child)) :=
    .conjI (ProjectCompilerCompleteIntro.check_output_natural advance w n x b child query) (.eqRefl w)
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r w)).conj (SyntaxLogicalSyntax.singleCode tag (r w) (r child) (v 0)))
    (SyntaxConstructors.exists_constructor hZ 1 tag w (fun _ => child) hw input) _ ?_
  intro l Δ r roots zf move newRoot
  let R := roots 0
  move_facts move with [hw => ω, actual => oldCode : ProjectCompilerCodeSyntax.compiled_rename]
  have guards := ProjectCompilerCodeProperties.guards (r w) (r n) (r b) (r root) oldCode
  move_facts move with [raw => raw' : SyntaxLogicalSyntax.singleCode_rename,
    query => query' : ProjectCompilerCaseSyntax.check_rename]
  rw [ProjectCompilerRecursiveSyntax.parameters_map w r] at query'
  have cases := ProjectCompilerCompleteConstructors.single_cases tag advance legal (r w) (r b) (r z) (r n) R
    (ProjectCompilerCaseIntro.single_case tag advance codeMatrix (parameters (r w))
      (r w) (r b) (r n) R (r x) (r child) (.conjI raw' (.conjI query' (.conjR newRoot))))
  have constructed := ProjectCompilerCompleteIntro.of_cases zf (r w) (r n) (r b) R (r z) ω
    (.conjL guards) (.conjL (.conjR guards)) (.conjL newRoot) (of_eq (empty_rename _ r) (move hz)) cases
  have same := ProjectCompilerUnique.unique_outputs zf (r w) (r n) (r b) R (r root) ω constructed oldCode
  let target := SyntaxLogicalSyntax.singleCode tag (r w).castSucc (r child).castSucc (Fin.last l)
  have atNew : Derives Δ (target.instantiate R) := by
    simpa only [target, Formula.instantiate, SyntaxLogicalSyntax.singleCode_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq] using (Derives.conjR newRoot)
  simpa only [target, Formula.instantiate, SyntaxLogicalSyntax.singleCode_rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, id_eq] using (Derives.eqSubst target same atNew)

private theorem original_binary_root {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w z n b x y X Y root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (raw : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (left : Derives Γ (ProjectCompilerCaseSyntax.queried codeMatrix (parameters w) n x b X))
    (right : Derives Γ (ProjectCompilerCaseSyntax.queried codeMatrix (parameters w) n y b Y)) :
    Derives Γ (SyntaxLogicalSyntax.binaryCode kind w X Y root) := by
  have input : Derives Γ (SyntaxForestSyntax.inputs 2 w (SyntaxAtomSyntax.two X Y)) :=
    .conjI (ProjectCompilerCompleteIntro.query_output_natural w n x b X left)
      (.conjI (ProjectCompilerCompleteIntro.query_output_natural w n y b Y right) (.eqRefl w))
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r w)).conj (SyntaxLogicalSyntax.binaryCode kind (r w) (r X) (r Y) (v 0)))
    (SyntaxConstructors.exists_constructor hZ 2 (SyntaxLogicalSyntax.binaryTag kind) w (SyntaxAtomSyntax.two X Y) hw input) _ ?_
  intro l Δ r roots zf move newRoot
  let R := roots 0
  move_facts move with [hw => ω, actual => prior : ProjectCompilerCodeSyntax.compiled_rename]
  have guards := ProjectCompilerCodeProperties.guards (r w) (r n) (r b) (r root) prior
  move_facts move with [raw => hd : SyntaxLogicalSyntax.binaryCode_rename,
    left => hX : ProjectCompilerCaseSyntax.queried_rename, right => hY : ProjectCompilerCaseSyntax.queried_rename]
  rw [ProjectCompilerRecursiveSyntax.parameters_map w r] at hX hY
  have cases := ProjectCompilerCompleteConstructors.binary_cases kind (r w) (r b) (r z) (r n) R
    (ProjectCompilerCaseIntro.binary_case kind codeMatrix (parameters (r w)) (r w) (r b) (r n) R
      (r x) (r y) (r X) (r Y) (.conjI hd (.conjI hX (.conjI hY (.conjR newRoot)))))
  have candidate := ProjectCompilerCompleteIntro.of_cases zf (r w) (r n) (r b) R (r z) ω
    (.conjL guards) (.conjL (.conjR guards)) (.conjL newRoot) (of_eq (empty_rename _ r) (move hz)) cases
  have same := ProjectCompilerUnique.unique_outputs zf (r w) (r n) (r b) R (r root) ω candidate prior
  let target := SyntaxLogicalSyntax.binaryCode kind (r w).castSucc (r X).castSucc (r Y).castSucc (Fin.last l)
  have atNew : Derives Δ (target.instantiate R) := by
    simpa only [target, Formula.instantiate, SyntaxLogicalSyntax.binaryCode_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq] using (Derives.conjR newRoot)
  simpa only [target, Formula.instantiate, SyntaxLogicalSyntax.binaryCode_rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, id_eq] using (Derives.eqSubst target same atNew)

/-- The exact children at an actual binary root may be compiled in sequence.
The parent exposes both preserved child tables and its truth law. -/
theorem with_compiled_binary {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.binaryCase kind w b f n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y X Y : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (.mem x (r n)) → Derives Δ (.mem y (r n)) →
      Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) x (r b) (r f)) →
      Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) y (r b) (r f)) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) x (r b) X) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) y (r b) Y) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) x y (r n)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) X Y (r root)) →
      BinaryProgramAssembly Δ kind (r w) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 2
    (fun r v => ProjectSourceCodeRecursiveSyntax.binaryFields kind (r w) (r b) (r f) (v 0) (v 1) (r n))
    (.conjR parsed) out ?_
  intro l Δ r xs zf move fields
  let x := xs 0
  let y := xs 1
  move_facts move with [hw => omega₁, hz => zero₁ : empty_rename]
  have src := Derives.conjR (.conjR (.conjR fields))
  have first := ProjectCompilerComplete.output_exists zf (r w) x (r b) (r f) (r z) omega₁ zero₁ (.conjL src)
  have second := ProjectCompilerComplete.output_exists zf (r w) y (r b) (r f) (r z) omega₁ zero₁ (.conjR src)
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => ProjectCompilerCodeSyntax.compiled (s (r w)) (s x) (s (r b)) (v 0)) first (out.rename r) ?_
  intro k Ξ s ys zf' step left
  let X := ys 0
  have other := of_eq (ProjectCompilerCompleteSyntax.existsOutput_rename _ _ _ s) (step second)
  refine NativeProofQuotation.eliminate_objects zf' 1
    (fun t v => ProjectCompilerCodeSyntax.compiled (t (s (r w))) (t (s y)) (t (s (r b))) (v 0)) other _ ?_
  intro u Ω t zs zf'' next right
  let e := t ∘ s ∘ r
  let x' := t (s x)
  let y' := t (s y)
  let X' := t X
  let Y := zs 0
  have pass {P : Formula m} (pr : Derives Γ P) : Derives Ω (P.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (next (step (move pr)))
  have ω := of_eq (omega_rename _ e) (pass hw)
  have code := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ t) (next left)
  have hx : Derives Ω (.mem x' (e n)) := next (step (.conjL (.conjR fields)))
  have hy : Derives Ω (.mem y' (e n)) := next (step (.conjL (.conjR (.conjR fields))))
  have raw := of_eq (by simp only [SyntaxLogicalSyntax.binaryCode_rename]; rfl) (next (step (.conjL fields)))
  have hX := ProjectCompilerCompleteQuerySyntax.query_of_output (e w) (e n) x' (e b) X' hx code
  have hY := ProjectCompilerCompleteQuerySyntax.query_of_output (e w) (e n) y' (e b) Y hy right
  have atRoot := original_binary_root zf'' kind (e w) (e z) (e n) (e b) x' y' X' Y (e root) ω
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (pass actual)) raw hX hY
  have body₁ := of_eq (by simp only [ProjectSourceCodeSyntax.sourceCode_rename]; rfl) (next (step (.conjL src)))
  have body₂ := of_eq (by simp only [ProjectSourceCodeSyntax.sourceCode_rename]; rfl) (next (step (.conjR src)))
  exact of_eq (by simp only [rename_comp]; rfl)
    (use e x' y' X' Y zf'' pass hx hy body₁ body₂ code right raw atRoot
      (binary_program_assembly zf'' kind (e w) ω))

/-- Retain the actual raw and compiled children of a source negation without
changing the scope. The donor extension uses that child's root twice. -/
theorem with_compiled_neg {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleCase 4 false w b f n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x child : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (.mem x (r n)) →
      Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) x (r b) (r f)) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) x (r b) child) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 4 (r w) x (r n)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 4 (r w) child (r root)) →
      (∀ a len F k : Fin l, Derives Δ (.mem k len) →
        Derives Δ (programCode.rename (codeSlots (r w) a len F k)) →
        Derives Δ (appendedNor.rename (codeSlots (r w) k len F k))) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => ProjectSourceCodeRecursiveSyntax.singleFields 4 false (r w) (r b) (r f) (v 0) (r n))
    (.conjR parsed) out ?_
  intro l Δ r xs zf move fields
  let x := xs 0
  have childExists := ProjectCompilerComplete.output_exists zf (r w) x (r b) (r f) (r z)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (.conjR (.conjR fields))
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => ProjectCompilerCodeSyntax.compiled (s (r w)) (s x) (s (r b)) (v 0))
    childExists (out.rename r) ?_
  intro k Ξ s ys zf' step child
  let e := s ∘ r
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename e) :=
    of_eq (rename_comp P r s) (step (move hP))
  have ω := of_eq (omega_rename _ e) (pass hw)
  have raw := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (step (.conjL fields))
  have less := step (.conjL (.conjR fields))
  have query := ProjectCompilerCompleteQuerySyntax.query_of_output (e w) (e n) (s x) (e b) (ys 0) less child
  have atRoot := original_unary_root zf' 4 false (Or.inl ⟨rfl, rfl⟩) (e w) (e z) (e n) (e b) (s x) (ys 0) (e root)
    ω (of_eq (empty_rename _ e) (pass hz)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (pass actual)) raw query
  exact of_eq (rename_comp out r s).symm (use e (s x) (ys 0) zf' pass less
    (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ s) (step (.conjR (.conjR fields))))
    child raw atRoot (fun a len F k hk => append_nor_source zf' (e w) k a len F k ω hk))

/-- On a quantified branch of the actual Project compiler, retain the
source child, its scope successor and its compiled code at the given output
root. In the free-first layout, the new binder occupies the old limit
`f + b` and the child layout extends that limit by exactly one. The child
program can be extended at that computed slot in the same object context. -/
theorem with_compiled_binding (universal : Bool) {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleCase (if universal then 9 else 10) true w b f n))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x B child i limit : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode (if universal then 9 else 10) (r w) x (r n)) →
      Derives Δ (.mem x (r n)) → Derives Δ (successor B (r b)) →
      Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) x B (r f)) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) x B child) →
      Derives Δ (SyntaxLogicalSyntax.singleCode (if universal then 9 else 10) (r w) child (r root)) →
      Derives Δ (.mem i (r w)) → Derives Δ (sum (r w) (r f) (r b) i) →
      Derives Δ (sum (r w) (r f) B limit) → Derives Δ (successor limit i) →
      (∀ p d D : Fin l, Derives Δ (.mem p (r w)) → Derives Δ (.mem d (r w)) →
        Derives Δ (.mem p i) → Derives Δ (sum (r w) p d i) → Derives Δ (successor D d) →
        Derives Δ ((Formula.mem p limit).conj (sum (r w) p D limit))) →
      (∀ p d : Fin l, Derives Δ (.mem p (r w)) → Derives Δ (successor d (r z)) →
        Derives Δ (sum (r w) p d limit) → Derives Δ (.equal p i)) →
      (if universal then ForallProgramAssembly Δ (r w) i else ExistsProgramAssembly Δ (r w) i) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let tag := if universal then 9 else 10
  have legal : (tag = 4 ∧ true = false) ∨ (tag = 9 ∧ true = true) ∨ (tag = 10 ∧ true = true) := by
    cases universal
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => ProjectSourceCodeRecursiveSyntax.singleFields tag true (r w) (r b) (r f) (v 0) (r n))
    (.conjR parsed) out ?_
  intro l Δ r vs zf move field
  let x := vs 0
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun s v => (successor (v 0) (s (r b))).conj (ProjectSourceCodeSyntax.sourceCode (s (r w)) (s x) (v 0) (s (r f))))
    (.conjR (.conjR field)) (out.rename r) ?_
  intro l₁ Δ₁ s bs zf₁ move₁ body
  let B := bs 0
  have ω₁ := of_eq (omega_rename w (s ∘ r)) (of_eq (rename_comp _ r s) (move₁ (move hw)))
  have z₁ := of_eq (empty_rename z (s ∘ r)) (of_eq (rename_comp _ r s) (move₁ (move hz)))
  have childExists := ProjectCompilerComplete.output_exists zf₁ (s (r w)) (s x) B (s (r f)) (s (r z)) ω₁ z₁ (.conjR body)
  refine NativeProofQuotation.eliminate_objects zf₁ 1
    (fun t v => ProjectCompilerCodeSyntax.compiled (t (s (r w))) (t (s x)) (t B) (v 0)) childExists _ ?_
  intro l₂ Δ₂ t cs zf₂ move₂ compiled
  let child := cs 0
  let e := t ∘ s ∘ r
  let x' := t (s x)
  let B' := t B
  have keep {P : Formula m} (hP : Derives Γ P) : Derives Δ₂ (P.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (move₂ (move₁ (move hP)))
  have ω := of_eq (omega_rename _ e) (keep hw)
  have raw : Derives Δ₂ (SyntaxLogicalSyntax.singleCode tag (e w) x' (e n)) :=
    of_eq (by simp only [SyntaxLogicalSyntax.singleCode_rename]; rfl)
      (move₂ (move₁ (.conjL field)))
  have less : Derives Δ₂ (.mem x' (e n)) := move₂ (move₁ (.conjL (.conjR field)))
  have next : Derives Δ₂ (successor B' (e b)) :=
    of_eq (successor_rename _ _ t) (move₂ (.conjL body))
  have query := ProjectCompilerCompleteQuerySyntax.query_of_output (e w) (e n) x' B' child less compiled
  have step := ProjectCompilerCompleteQuerySyntax.intro_advanced (e w) (e n) x' (e b) child B' next query
  have ctor := original_unary_root zf₂ tag true legal (e w) (e z) (e n) (e b) x' child (e root)
    ω (of_eq (empty_rename _ e) (keep hz)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (keep actual)) raw step
  have childSource := of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ t) (move₂ (.conjR body))
  have boundIn : Derives Δ₂ (.mem (e b) (e w)) := keep (.conjL (.conjL parsed))
  have freeIn : Derives Δ₂ (.mem (e f) (e w)) := keep (.conjR (.conjL parsed))
  refine with_binder_slot zf₂ (e w) (e f) (e b) B' ω freeIn boundIn next _ ?_
  intro l₄ Δ₄ v i limit zf₄ move₄ inOmega start ending adjacent
  have keep' {P : Formula m} (hP : Derives Γ P) : Derives Δ₄ (P.rename (v ∘ e)) :=
    of_eq (rename_comp P e v) (move₄ (keep hP))
  have omega' := of_eq (omega_rename _ (v ∘ e)) (keep' hw)
  have zero' := of_eq (empty_rename _ (v ∘ e)) (keep' hz)
  have assemble : if universal then ForallProgramAssembly Δ₄ (v (e w)) i else ExistsProgramAssembly Δ₄ (v (e w)) i := by
    cases universal
    · exact exists_program_assembly zf₄ (v (e w)) i omega' inOmega
    · exact fun a n F k => forall_program_source zf₄ (v (e w)) a i n F k omega' inOmega
  have result := use (v ∘ e) (v x') (v B') (v child) i limit zf₄ keep'
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ v) (move₄ raw))
    (move₄ less) (of_eq (successor_rename _ _ v) (move₄ next))
    (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ v) (move₄ childSource))
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ v) (move₄ compiled))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ v) (move₄ ctor)) inOmega start ending adjacent
    (fun p d D hp hd inherited old shifted => .conjI (InsertLogic.old_member limit i i p adjacent inherited)
      (ZFArithmetic.add_succ_backward zf₄ (v (e w)) p d D i limit omega' hp hd shifted old adjacent))
    (fun p d hp hd read => fresh_slot_from_sum zf₄ (v (e w)) (v (e z)) i limit p d
      omega' zero' inOmega hp adjacent hd read) assemble
  exact of_eq (by simp only [rename_comp]; rfl) result

end SourceBinder

section BodyInduction
open PPAC.Migration.Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)

/-- Slots are omega, zero, raw Project code, bound depth, free length and
the actual original compiler output. The trace is a source formula. -/
def bodyTraceSlots {V : Type} (w z n b f root : V) : Fin 6 → V :=
  Fin.cases w (codeSlots z n b f root)

private theorem bodyTraceSlots_comp {V W : Type} (r : V → W) (w z n b f root : V) :
    (fun j => r (bodyTraceSlots w z n b f root j)) = bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root) := by
  funext j
  refine Fin.cases rfl (fun k => ?_) j
  exact congrFun (codeSlots_comp r z n b f root) k

private def bodyTraceBody (trace : Formula 6) {m : Nat} (w z n : Fin m) : Formula (m+3) :=
  (ProjectSourceCodeSyntax.sourceCode (old 3 w) (old 3 n) (slot 3 0) (slot 3 1)).imp
    ((ProjectCompilerCodeSyntax.compiled (old 3 w) (old 3 n) (slot 3 0) (slot 3 2)).imp
      (trace.rename (bodyTraceSlots (old 3 w) (old 3 z) (old 3 n) (slot 3 0) (slot 3 1) (slot 3 2))))

def bodyTraceCovered (trace : Formula 6) {m : Nat} (w z n : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 (bodyTraceBody trace w z n)

private theorem bodyTraceCovered_rename (trace : Formula 6) {m l : Nat} (w z n : Fin m) (r : Fin m → Fin l) :
    (bodyTraceCovered trace w z n).rename r = bodyTraceCovered trace (r w) (r z) (r n) := by
  simp only [bodyTraceCovered, OriginalUniversalBlock.allMany_rename, bodyTraceBody, Source.Formula.rename,
    ProjectSourceCodeSyntax.sourceCode_rename, ProjectCompilerCodeSyntax.compiled_rename,
    rename_comp, bodyTraceSlots_comp, lift_old, lift_slot]

/-- The hypothesis is indexed by strict membership of the raw code; the
child is free to use its actual successor scope and its own compiler output. -/
def bodyTraceBelow (trace : Formula 6) {m : Nat} (w z n : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) n.castSucc).imp (bodyTraceCovered trace w.castSucc z.castSucc (Fin.last m)))

derive_rename bodyTraceBelow (trace : Formula 6) {m l : Nat} (w z n : Fin m) (r : Fin m → Fin l) by
  simp only [bodyTraceBelow, Source.Formula.rename, bodyTraceCovered_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

theorem body_trace_at (trace : Formula 6) {m : Nat} {Γ : Context m} (w z n b f root : Fin m)
    (covered : Derives Γ (bodyTraceCovered trace w z n))
    (source : Derives Γ (ProjectSourceCodeSyntax.sourceCode w n b f))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root)) :
    Derives Γ (trace.rename (bodyTraceSlots w z n b f root)) := by
  have inst := OriginalUniversalBlock.at_many 3 (bodyTraceBody trace w z n) (SyntaxAtomSyntax.three b f root) covered
  simp only [bodyTraceBody, Source.Formula.rename, ProjectSourceCodeSyntax.sourceCode_rename,
    ProjectCompilerCodeSyntax.compiled_rename, rename_comp, bodyTraceSlots_comp, assign_old, assign_slot] at inst
  exact .impE (.impE inst source) actual

theorem body_trace_child (trace : Formula 6) {m : Nat} {Γ : Context m} (w z n x b f root : Fin m)
    (smaller : Derives Γ (.mem x n)) (below : Derives Γ (bodyTraceBelow trace w z n))
    (source : Derives Γ (ProjectSourceCodeSyntax.sourceCode w x b f))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w x b root)) :
    Derives Γ (trace.rename (bodyTraceSlots w z x b f root)) := by
  have inst := Derives.allE x below
  have atChild : Derives Γ ((Formula.mem x n).imp (bodyTraceCovered trace w z x)) :=
    of_eq (by simp only [Formula.instantiate, Source.Formula.rename, bodyTraceCovered_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) inst
  exact body_trace_at trace w z x b f root (.impE atChild smaller) source actual

private def bodyTraceMatrix (trace : Formula 6) : Formula 3 := bodyTraceCovered trace 0 1 2

private theorem body_trace_matrix_pred (trace : Formula 6) {m : Nat} (r : Fin 2 → Fin m) (x : Fin m) :
    MinimalPredicates.pred (bodyTraceMatrix trace) r x = bodyTraceCovered trace (r 0) (r 1) x := by
  simp only [bodyTraceMatrix, MinimalPredicates.pred, bodyTraceCovered_rename] <;> rfl

/-- Body compilation is an object set induction on the raw Project code.
The step receives the original disjunction of cases at that exact code,
with the actual independent compiler result held fixed. -/
theorem all_body_traces (trace : Formula 6) {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z : Fin m) (hw : Derives Γ (omega w))
    (step : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (n b f root : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyTraceBelow trace (r w) (r z) n) →
      Derives Δ (ProjectSourceCodeRecursiveSyntax.allCases (r w) n b f) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) n b root) →
      Derives Δ (trace.rename (bodyTraceSlots (r w) (r z) n b f root))) :
    Derives Γ (.all (bodyTraceCovered trace w.castSucc z.castSucc (Fin.last m))) := by
  let params := SyntaxAtomSyntax.two w z
  have progress : Derives Γ (SetInductionSyntax.progressive (bodyTraceMatrix trace) params) := by
    simp only [SetInductionSyntax.progressive, SetInductionSyntax.below, body_trace_matrix_pred, paramsUp, params]
    let n := Fin.last m
    assume_object [1] I : bodyTraceBelow trace w.castSucc z.castSucc n in_context Δ := (Context.image Formula.raise Γ)
    change Derives Δ (bodyTraceCovered trace w.castSucc z.castSucc n)
    apply OriginalUniversalBlock.intro_many 3 (bodyTraceBody trace w.castSucc z.castSucc n)
    apply Derives.impI
    apply Derives.impI
    let r : Fin m → Fin (m+1+3) := old 3 ∘ Fin.castSucc
    let N : Fin (m+1+3) := old 3 n
    let B : Fin (m+1+3) := slot 3 0
    let F : Fin (m+1+3) := slot 3 1
    let R : Fin (m+1+3) := slot 3 2
    let S := ProjectSourceCodeSyntax.sourceCode (r w) N B F
    let Q := ProjectCompilerCodeSyntax.compiled (r w) N B R
    let Ξ := Context.add Q (Context.add S (raisedContext 3 Δ))
    have carry {P : Formula m} (hP : Derives Γ P) : Derives Ξ (P.rename r) :=
      of_eq (rename_comp P Fin.castSucc (old 3)) (add (HornBinderRules.under_body 3 (under hP I) S) Q)
    have zf : ZFContext.Evidence Ξ := ZFContext.add (HornBinderRules.zf_body 3 (ZFContext.under hZ I) S) Q
    have ih : Derives Δ I := .hyp (Or.inl rfl)
    have lower : Derives Ξ (bodyTraceBelow trace (r w) (r z) N) := of_eq
      (bodyTraceBelow_rename trace w.castSucc z.castSucc n (old 3))
      (add (HornBinderRules.under_body 3 ih S) Q)
    have source : Derives Ξ S := .hyp (Or.inr (Or.inl rfl))
    have ω := of_eq (omega_rename _ r) (carry hw)
    have parsed := Derives.impE (.conjL (ProjectSourceCodeRecursive.recursive_iff zf (r w) N B F ω)) source
    exact step r N B F R zf carry lower (.conjR parsed) (.hyp (Or.inl rfl))
  have proved := SetInduction.all_holds (bodyTraceMatrix trace) params (ZFContext.separation hZ (bodyTraceMatrix trace).neg)
    (ZFContext.arithmetic hZ).base.foundation (ZFContext.closed hZ ObjectTransitiveCover.source_cover) progress
  exact of_eq (by simp only [SetInductionSyntax.holds, body_trace_matrix_pred, paramsUp, params] <;> rfl) proved

/-- Specialize the object induction at an already checked compiler row. -/
theorem body_trace_at_compiled_row (trace : Formula 6) {m l : Nat} {Γ : Context m} {Δ : Context l}
    (r : Fin m → Fin l) (w z : Fin m) (n b f root : Fin l)
    (covered : Derives Γ (.all (bodyTraceCovered trace w.castSucc z.castSucc (Fin.last m))))
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (source : Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) n b f))
    (actual : Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) n b root)) :
    Derives Δ (trace.rename (bodyTraceSlots (r w) (r z) n b f root)) := by
  have all : Derives Δ (.all (bodyTraceCovered trace (r w).castSucc (r z).castSucc (Fin.last l))) :=
    of_eq (by simp only [Source.Formula.rename, bodyTraceCovered_rename,
      Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) (move covered)
  have atRaw : Derives Δ (bodyTraceCovered trace (r w) (r z) n) :=
    of_eq (by simp only [Source.Formula.instantiate, bodyTraceCovered_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.allE n all)
  exact body_trace_at trace (r w) (r z) n b f root atRaw source actual

/-- Read the induction at the actual preimage of the filter matrix.
The original scope and compiler result are held fixed. -/
theorem with_filter_body_trace {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (trace : Formula 6) (w z scope matrix : Fin m)
    (origin : Derives Γ (.ex ((ProjectSourceCodeSyntax.sourceCode w.castSucc (Fin.last m) scope.castSucc z.castSucc).conj
      (ProjectCompilerCodeSyntax.compiled w.castSucc (Fin.last m) scope.castSucc matrix.castSucc))))
    (checked : Derives Γ (.all (bodyTraceCovered trace w.castSucc z.castSucc (Fin.last m))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (trace.rename (bodyTraceSlots (r w) (r z) raw (r scope) (r z) (r matrix))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (ProjectSourceCodeSyntax.sourceCode (r w) (v 0) (r scope) (r z)).conj
      (ProjectCompilerCodeSyntax.compiled (r w) (v 0) (r scope) (r matrix))) origin out ?_
  intro l Δ r v zf move preimage
  exact use r (v 0) zf move
    (body_trace_at_compiled_row trace r w z (v 0) (r scope) (r z) (r matrix) checked move
      (.conjL preimage) (.conjR preimage))

/-- A donor program for one actual source node. The evidence can refer to
the original compiler output and to all four fields of the donor program. -/
def bodyDonorAt (evidence : Formula 10) {m : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) : Formula m :=
  (programCode.rename (codeSlots (node 0) (code 0) (code 1) (code 2) (code 3))).conj
    (evidence.rename (Fin.addCases node code))

private theorem bodyDonorAt_rename (evidence : Formula 10) {m l : Nat}
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (bodyDonorAt evidence node code).rename r = bodyDonorAt evidence (r ∘ node) (r ∘ code) := by
  have slots : (fun i : Fin 10 => r (Fin.addCases node code i)) = (fun i : Fin 10 =>
      Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin l) (r ∘ node) (r ∘ code) i) := by
    funext i
    refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) i
    · simp only [Function.comp_apply, Fin.addCases_left]
    · simp only [Function.comp_apply, Fin.addCases_right]
  simp only [bodyDonorAt, Source.Formula.rename, rename_comp, slots, codeSlots_comp, Function.comp_apply] <;> rfl

/-- An initial instruction program for the sequential donor compiler. -/
def donorSeed {m : Nat} (w : Fin m) : Formula m :=
  existsMany 4 (programCode.rename (codeSlots (old 4 w) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)))

attribute [local irreducible] atomProgram programCode in
private theorem donor_seed_exists {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (donorSeed w) := by
  have zero := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  let seed := (atomProgram true).rename (atomSlots w z z)
  let law := seed.imp (donorSeed w)
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    let N := Project.FirstOrderSemantics.reduct M
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics N.mem _).mpr
    intro v typed
    have layout : (fun j => v (atomSlots w z z j)) = atomSlots (v w) (v z) (v z) := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) j <;> rfl
    have original := (DefinableMinimaChoice.realize_rename N.mem (atomProgram true) (atomSlots w z z) v).mp typed
    rw [layout] at original
    obtain ⟨a, len, rows, root, _, code, _⟩ := (atom_program_realizes hM true _ _ _).mp original
    let push {k : Nat} (env : Fin k → M.Carrier .set) (x : M.Carrier .set) :
        Fin (k+1) → M.Carrier .set := Fin.lastCases x env
    have keep {k : Nat} (env : Fin k → M.Carrier .set) (x : M.Carrier .set) (i : Fin k) :
        push env x i.castSucc = env i :=
      Fin.lastCases_castSucc (motive := fun _ => M.Carrier .set) i
    have latest {k : Nat} (env : Fin k → M.Carrier .set) (x : M.Carrier .set) :
        push env x (Fin.last k) = x :=
      Fin.lastCases_last (motive := fun _ => M.Carrier .set)
    let values : Fin (m+4) → M.Carrier .set := push (push (push (push v a) len) rows) root
    have rootLayout : (fun j => values (codeSlots (old 4 w) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) j)) =
        codeSlots (v w) a len rows root := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) j
      · change values (old 4 w) = v w
        exact (keep (push (push (push v a) len) rows) root _).trans
          ((keep (push (push v a) len) rows _).trans ((keep (push v a) len _).trans (keep v a w)))
      · change values (Fin.last m).castSucc.castSucc.castSucc = a
        exact (keep (push (push (push v a) len) rows) root _).trans
          ((keep (push (push v a) len) rows _).trans ((keep (push v a) len _).trans (latest v a)))
      · change values (Fin.last (m+1)).castSucc.castSucc = len
        exact (keep (push (push (push v a) len) rows) root _).trans
          ((keep (push (push v a) len) rows _).trans (latest (push v a) len))
      · change values (Fin.last (m+2)).castSucc = rows
        exact (keep (push (push (push v a) len) rows) root _).trans (latest (push (push v a) len) rows)
      · change values (Fin.last (m+3)) = root
        exact latest (push (push (push v a) len) rows) root
    refine ⟨a, len, rows, root, ?_⟩
    apply (DefinableMinimaChoice.realize_rename N.mem programCode _ values).mpr
    rw [rootLayout]
    exact (program_code_realizes hM _ _ _ _ _).mpr code
  have checked := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE checked (atom_program_source hZ true w z z hw zero zero)

private def constantDonorLeaf (truth : Bool) : Formula 10 :=
  (SyntaxAtomSyntax.nullary truth 0 3 4 2).conj
    ((Source.Formula.equal 2 5).conj ((constantEvaluation truth).rename (constantSlots 0 6)))

/-- Both original nullary cases use the same donor record and retain the
actual Project output alongside the evaluation of its donor root. -/
def constantDonorEvidence : Formula 10 := (constantDonorLeaf false).disj (constantDonorLeaf true)

/-- Retain the given program while appending the actual nullary compiler row,
with the same interface used by the binary atom extensions. -/
theorem with_constant_donor_extension {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (truth : Bool) (w z n b f root : Fin m) (hw : Derives Γ (omega w))
    (parsed : Derives Γ (SyntaxAtomSyntax.nullary truth w b f n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (a len F previous : Fin m) (initial : Derives Γ (programCode.rename (codeSlots w a len F previous)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt constantDonorEvidence
        (bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)) code) →
      Derives Δ (programPrefix.rename (prefixSlots (r len) (r F) (code 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have output := compiled_constant_program hZ truth w n b f root a len F previous hw actual parsed initial
  refine NativeProofQuotation.eliminate_objects hZ 4
    (fun r v => constantResultAt truth (r w) (r len) (r F) (v 0) (v 1) (v 2) (v 3)) (.conjR output) out ?_
  intro l Δ r v zf move result
  let atNode := bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)
  let roles : Fin 10 → Fin l := fun j => Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin l) atNode v j
  have leaf := of_eq (SyntaxAtomSyntax.nullary_rename _ _ _ _ _ r) (move parsed)
  have equation : Derives Δ (.equal (r n) (r root)) := move (.conjL output)
  have tagged : Derives Δ ((constantDonorLeaf truth).rename roles) := by
    simp only [constantDonorLeaf, Source.Formula.rename, SyntaxAtomSyntax.nullary_rename, rename_comp, constantSlots_comp]
    exact .conjI leaf (.conjI equation (.conjR (.conjR result)))
  have flags : Derives Δ (constantDonorEvidence.rename roles) := by
    cases truth
    · exact .disjL tagged
    · exact .disjR tagged
  exact use r v zf move (.conjI (.conjL result) flags) (.conjL (.conjR result))

def atomDonorRow (equality : Bool) {m : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (v : Fin 10 → Fin m) : Formula m :=
  (NaturalAdditionSyntax.sum (node 0) (node 4) (node 3) (v 0)).conj
    ((ProjectAtomicSyntax.compiled (if equality then 1 else 0) (node 0) (node 3) (node 1)
      (v 1) (v 2) (node 2) (node 5)).conj
      ((boundReadAt (node 0) (node 3) (node 4) (v 0) (v 1) (v 3) (v 4) (v 5)).conj
        ((boundReadAt (node 0) (node 3) (node 4) (v 0) (v 2) (v 6) (v 7) (v 8)).conj
          ((programInstruction (if equality then 1 else 0)).rename
            (codeSlots (v 5) (code 3) (code 2) (v 8) (v 9))))))

theorem atomDonorRow_rename (equality : Bool) {m l : Nat} (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (v : Fin 10 → Fin m) (r : Fin m → Fin l) :
    (atomDonorRow equality node code v).rename r =
      atomDonorRow equality (r ∘ node) (r ∘ code) (r ∘ v) := by
  simp only [atomDonorRow, Source.Formula.rename, NaturalAdditionSyntax.sum_rename, ProjectAtomicSyntax.compiled_rename,
    boundReadAt_rename, rename_comp, codeSlots_comp, Function.comp_apply]

private def donorLeaf {k : Nat} (row : {m : Nat} → (Fin 6 → Fin m) → (Fin 4 → Fin m) → (Fin k → Fin m) → Formula m) :
    Formula 10 :=
  existsMany k (row (fun i => old k (i.castAdd 4)) (fun i => old k (i.natAdd 6)) (slot k))

private abbrev atomDonorLeaf (equality : Bool) : Formula 10 := donorLeaf (atomDonorRow equality)

/-- Both primitive atom branches retain the actual compiler result, operand
positions, and the instruction in the donor's own table. -/
def atomDonorEvidence : Formula 10 := (atomDonorLeaf false).disj (atomDonorLeaf true)

private theorem donor_leaf_at {k : Nat}
    (row : {m : Nat} → (Fin 6 → Fin m) → (Fin 4 → Fin m) → (Fin k → Fin m) → Formula m)
    (renameRow : ∀ {m l : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (v : Fin k → Fin m)
      (r : Fin m → Fin l), (row node code v).rename r = row (r ∘ node) (r ∘ code) (r ∘ v))
    {m : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) :
    (donorLeaf row).rename (Fin.addCases node code) =
      existsMany k (row (old k ∘ node) (old k ∘ code) (slot k)) := by
  rw [donorLeaf, existsMany_rename, renameRow]
  have nodes : lift k (Fin.addCases node code) ∘ (fun i : Fin 6 => old k (i.castAdd 4)) = old k ∘ node := by
    funext i
    simp only [Function.comp_apply, lift_old, Fin.addCases_left]
  have codes : lift k (Fin.addCases node code) ∘ (fun i : Fin 4 => old k (i.natAdd 6)) = old k ∘ code := by
    funext i
    simp only [Function.comp_apply, lift_old, Fin.addCases_right]
  rw [nodes, codes, show lift k (Fin.addCases node code) ∘ slot k = slot k from funext (lift_slot k _)]

private theorem donor_leaf_intro {k : Nat}
    (row : {m : Nat} → (Fin 6 → Fin m) → (Fin 4 → Fin m) → (Fin k → Fin m) → Formula m)
    (renameRow : ∀ {m l : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (v : Fin k → Fin m)
      (r : Fin m → Fin l), (row node code v).rename r = row (r ∘ node) (r ∘ code) (r ∘ v))
    {m : Nat} {Γ : Context m}
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (v : Fin k → Fin m)
    (proof : Derives Γ (row node code v)) :
    Derives Γ ((donorLeaf row).rename (Fin.addCases node code)) := by
  rw [donor_leaf_at row renameRow]
  apply HornBinderRules.intro_many k _ v
  have fillNodes : assign k v ∘ (old k ∘ node) = node := funext (fun i => assign_old k v (node i))
  have fillCode : assign k v ∘ (old k ∘ code) = code := funext (fun i => assign_old k v (code i))
  rw [renameRow, fillNodes, fillCode, show assign k v ∘ slot k = v from funext (assign_slot k v)]
  exact proof

set_option maxHeartbeats 1200000 in
/-- Append the actual atomic instruction to a supplied program. The prefix
proof allows a later binary parent to retain the previously compiled child. -/
theorem with_atom_donor_extension {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem f w))
    (parsed : Derives Γ (ProjectSourceAtomSyntax.binaryAtom (if equality then 1 else 0) w b n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (a len F previous : Fin m) (initial : Derives Γ (programCode.rename (codeSlots w a len F previous)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt atomDonorEvidence (bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)) code) →
      Derives Δ (programPrefix.rename (prefixSlots (r len) (r F) (code 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r w)).conj (NaturalAdditionSyntax.sum (r w) (r f) (r b) (v 0)))
    (ZFArithmetic.add_exists hZ w f b hw hf hb) out ?_
  intro l Δ r v zf move fields
  refine with_compiled_atom zf equality (r w) (r z) (r b) (r f) (v 0) (r n) (r root)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (move hf) (.conjR fields)
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move actual))
    (of_eq (ProjectSourceAtomSyntax.binaryAtom_rename _ _ _ _ r) (move parsed)) (out.rename r) ?_
  intro k Θ s x y j d p j' d' q zf₁ step atRoot left right _
  let e := s ∘ r
  have pass {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P r s) (step (move proof))
  have first : Derives Θ (.mem p (e w)) := .conjL (.conjR (.conjR (.conjR (.conjR left))))
  have second : Derives Θ (.mem q (e w)) := .conjL (.conjR (.conjR (.conjR (.conjR right))))
  have initial' : Derives Θ (programCode.rename (codeSlots (e w) (e a) (e len) (e F) (e previous))) := by
    simpa only [programCode_at_rename, e, Function.comp_apply] using pass initial
  have packed := append_atom_source zf₁ equality (e w) p q (e a) (e len) (e F) (e previous)
    (of_eq (omega_rename _ e) (pass hw)) first second initial'
  refine of_eq (rename_comp out r s).symm ?_
  refine with_appended_program zf₁ (if equality then 1 else 0) (e w) p (e len) (e F) q packed (out.rename e) ?_
  intro h Ξ t donor endLength rows instruction zf₂ carry built operation retainedRows
  let u := t ∘ e
  let atNode := bodyTraceSlots (u w) (u z) (u n) (u b) (u f) (u root)
  let program : Fin 4 → Fin h := Fin.cases donor (SyntaxAtomSyntax.three endLength rows (u len))
  let evidence : Fin 10 → Fin h := Fin.cases (t (s (v 0)))
    (Fin.cases (t x) (Fin.cases (t y) (Fin.cases (t j) (Fin.cases (t d)
      (Fin.cases (t p) (Fin.cases (t j') (Fin.cases (t d') (Fin.cases (t q) (fun _ => instruction)))))))))
  have atSum := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (carry (step (.conjR fields))))
  have row : Derives Ξ (atomDonorRow equality atNode program evidence) :=
    .conjI atSum (.conjI (of_eq (ProjectAtomicSyntax.compiled_rename _ _ _ _ _ _ _ _ t) (carry atRoot))
      (.conjI (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ t) (carry left))
        (.conjI (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ t) (carry right)) operation)))
  have leaf := donor_leaf_intro (atomDonorRow equality) (atomDonorRow_rename equality) atNode program evidence row
  have flags : Derives Ξ (atomDonorEvidence.rename (Fin.addCases atNode program)) := by
    cases equality
    · exact .disjL leaf
    · exact .disjR leaf
  exact of_eq (rename_comp out e t).symm (use u program zf₂
    (fun proof => of_eq (rename_comp _ e t) (carry (pass proof))) (.conjI built flags) retainedRows)

def subsetDonorRow {m : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (v : Fin 10 → Fin m) : Formula m :=
  (NaturalAdditionSyntax.sum (node 0) (node 4) (node 3) (v 0)).conj
    ((ProjectAtomicSyntax.sourceAt 2 (node 0) (node 3) (v 1) (v 2) (node 2)).conj
      ((Formula.equal (v 9) (node 5)).conj
        ((ProjectSubsetSyntax.expanded (node 0) (node 3) (node 1) (v 1) (v 2) (v 9)).conj
          ((boundReadAt (node 0) (node 3) (node 4) (v 0) (v 1) (v 3) (v 4) (v 5)).conj
            ((boundReadAt (node 0) (node 3) (node 4) (v 0) (v 2) (v 6) (v 7) (v 8)).conj
              (subsetEvaluation.rename (codeSlots (node 0) (v 0) (v 5) (v 8) (code 0))))))))

private theorem subsetDonorRow_rename {m l : Nat} (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (v : Fin 10 → Fin m) (r : Fin m → Fin l) :
    (subsetDonorRow node code v).rename r = subsetDonorRow (r ∘ node) (r ∘ code) (r ∘ v) := by
  simp only [subsetDonorRow, Source.Formula.rename, NaturalAdditionSyntax.sum_rename,
    ProjectAtomicSyntax.sourceAt_rename, ProjectSubsetSyntax.expanded_rename, boundReadAt_rename,
    rename_comp, codeSlots_comp, Function.comp_apply]

def subsetDonorEvidence : Formula 10 := donorLeaf subsetDonorRow

theorem subsetDonorEvidence_at {m} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) :
    subsetDonorEvidence.rename (Fin.addCases node code) =
      existsMany 10 (subsetDonorRow (old 10 ∘ node) (old 10 ∘ code) (slot 10)) :=
  donor_leaf_at subsetDonorRow subsetDonorRow_rename node code

set_option maxHeartbeats 1200000 in
/-- The subset leaf uses its actual Project expansion, with the fresh binder
at the two operands' real scope. It retains all rows of the input table. -/
theorem with_subset_donor_extension {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem f w))
    (parsed : Derives Γ (ProjectSourceAtomSyntax.binaryAtom 2 w b n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (a len F previous : Fin m) (initial : Derives Γ (programCode.rename (codeSlots w a len F previous)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt subsetDonorEvidence (bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)) code) →
      Derives Δ (programPrefix.rename (prefixSlots (r len) (r F) (code 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Formula.mem (v 0) (r w)).conj (NaturalAdditionSyntax.sum (r w) (r f) (r b) (v 0)))
    (ZFArithmetic.add_exists hZ w f b hw hf hb) out ?_
  intro l Δ r v zf move fields
  refine with_compiled_subset zf (r w) (r z) (r f) (r b) (r n) (r root) (v 0)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (move hf) (.conjR fields)
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move actual))
    (of_eq (ProjectSourceAtomSyntax.binaryAtom_rename _ _ _ _ r) (move parsed)) (out.rename r) ?_
  intro k Θ s x y j d p j' d' q canonical zf₁ step atNode equal expanded left right append
  let e := s ∘ r
  let i := s (v 0)
  have pass {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P r s) (step (move proof))
  have initial' : Derives Θ (programCode.rename (codeSlots (e w) (e a) (e len) (e F) (e previous))) := by
    simpa only [programCode_at_rename, e, Function.comp_apply] using pass initial
  refine of_eq (rename_comp out r s).symm ?_
  refine NativeProofQuotation.eliminate_objects zf₁ 4
    (fun t v => subsetResultAt (t (e w)) (t i) (t p) (t q) (t (e len)) (t (e F)) (v 0) (v 1) (v 2) (v 3))
    (append (e a) (e len) (e F) (e previous) initial') (out.rename e) ?_
  intro h Ξ t code zf₂ carry result
  let u := t ∘ e
  let nodes := bodyTraceSlots (u w) (u z) (u n) (u b) (u f) (u root)
  let values : Fin 10 → Fin h := Fin.cases (t i)
    (Fin.cases (t x) (Fin.cases (t y) (Fin.cases (t j) (Fin.cases (t d) (Fin.cases (t p)
      (Fin.cases (t j') (Fin.cases (t d') (Fin.cases (t q) (fun _ => t canonical)))))))))
  have atSum := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (carry (step (.conjR fields))))
  have row : Derives Ξ (subsetDonorRow nodes code values) :=
    .conjI atSum (.conjI (of_eq (ProjectAtomicSyntax.sourceAt_rename _ _ _ _ _ _ t) (carry atNode))
      (.conjI (carry equal) (.conjI (of_eq (ProjectSubsetSyntax.expanded_rename _ _ _ _ _ _ t) (carry expanded))
        (.conjI (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ t) (carry left))
          (.conjI (of_eq (boundReadAt_rename _ _ _ _ _ _ _ _ t) (carry right)) (.conjR (.conjR result)))))))
  have evidence := donor_leaf_intro subsetDonorRow subsetDonorRow_rename nodes code values row
  exact of_eq (rename_comp out e t).symm (use u code zf₂
    (fun proof => of_eq (rename_comp _ e t) (carry (pass proof)))
    (.conjI (.conjL result) evidence) (.conjL (.conjR result)))

def primitiveDonorEvidence : Formula 10 :=
  constantDonorEvidence.disj (atomDonorEvidence.disj subsetDonorEvidence)

set_option maxHeartbeats 1200000 in
/-- Dispatch the complete atomic case of the Project parser. Each arm
extends the same input table and returns its proof in the same record. -/
theorem with_primitive_donor_extension {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (parsed : Derives Γ (ProjectSourceAtomSyntax.atomic w b f n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (a len F previous : Fin m) (initial : Derives Γ (programCode.rename (codeSlots w a len F previous)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt primitiveDonorEvidence (bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)) code) →
      Derives Δ (programPrefix.rename (prefixSlots (r len) (r F) (code 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have constant (truth : Bool) {Δ : Context m} (zf : ZFContext.Evidence Δ)
      (carry : ∀ {P}, Derives Γ P → Derives Δ P)
      (branch : Derives Δ (SyntaxAtomSyntax.nullary truth w b f n)) : Derives Δ out := by
    refine with_constant_donor_extension zf truth w z n b f root (carry hw) branch (carry actual)
      a len F previous (carry initial) out ?_
    intro l Ξ r code zf₁ step result retainedRows
    exact use r code zf₁ (fun pr => step (carry pr)) (.conjI (.conjL result) (.disjL (.conjR result))) retainedRows
  have atom (equality : Bool) {Δ : Context m} (zf : ZFContext.Evidence Δ)
      (carry : ∀ {P}, Derives Γ P → Derives Δ P) (indices : Derives Δ (SyntaxTermSyntax.contexts w b f))
      (branch : Derives Δ (ProjectSourceAtomSyntax.binaryAtom (if equality then 1 else 0) w b n)) : Derives Δ out := by
    refine with_atom_donor_extension zf equality w z n b f root (carry hw) (carry hz)
      (.conjL indices) (.conjR indices) branch (carry actual) a len F previous (carry initial) out ?_
    intro l Ξ r code zf₁ step result retainedRows
    exact use r code zf₁ (fun pr => step (carry pr))
      (.conjI (.conjL result) (.disjR (.disjL (.conjR result)))) retainedRows
  have subset {Δ : Context m} (zf : ZFContext.Evidence Δ)
      (carry : ∀ {P}, Derives Γ P → Derives Δ P) (indices : Derives Δ (SyntaxTermSyntax.contexts w b f))
      (branch : Derives Δ (ProjectSourceAtomSyntax.binaryAtom 2 w b n)) : Derives Δ out := by
    refine with_subset_donor_extension zf w z n b f root (carry hw) (carry hz)
      (.conjL indices) (.conjR indices) branch (carry actual) a len F previous (carry initial) out ?_
    intro l Ξ r code zf₁ step result retainedRows
    exact use r code zf₁ (fun pr => step (carry pr))
      (.conjI (.conjL result) (.disjR (.disjR (.conjR result)))) retainedRows
  apply Derives.disjE parsed
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact constant false (ZFContext.add (ZFContext.add hZ _) _) (fun pr => add (add pr _) _) (.hyp (Or.inl rfl))
    · exact constant true (ZFContext.add (ZFContext.add hZ _) _) (fun pr => add (add pr _) _) (.hyp (Or.inl rfl))
  · apply Derives.disjE (.conjR (.hyp (Or.inl rfl)))
    · exact atom false (ZFContext.add (ZFContext.add hZ _) _) (fun pr => add (add pr _) _)
        (.conjL (.hyp (Or.inr (Or.inl rfl)))) (.hyp (Or.inl rfl))
    · apply Derives.disjE (.hyp (Or.inl rfl))
      · exact atom true (ZFContext.add (ZFContext.add (ZFContext.add hZ _) _) _) (fun pr => add (add (add pr _) _) _)
          (.conjL (.hyp (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inl rfl))
      · exact subset (ZFContext.add (ZFContext.add (ZFContext.add hZ _) _) _) (fun pr => add (add (add pr _) _) _)
          (.conjL (.hyp (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inl rfl))

private def bindingEvaluation (universal : Bool) : Formula 4 :=
  if universal then forallEvaluation else existsEvaluation

def bindingDonorRow (universal : Bool) (evidence : Formula 10) {m : Nat}
    (node : Fin 6 → Fin m) (v : Fin 11 → Fin m) (rootIndex : Fin m) : Formula m :=
  let tag := if universal then 9 else 10
  let original := (Formula.mem (v 0) (node 2)).conj
    ((SyntaxLogicalSyntax.singleCode tag (node 0) (v 0) (node 2)).conj
      ((successor (v 1) (node 3)).conj
        ((ProjectSourceCodeSyntax.sourceCode (node 0) (v 0) (v 1) (node 4)).conj
          ((ProjectCompilerCodeSyntax.compiled (node 0) (v 0) (v 1) (v 2)).conj
            ((SyntaxLogicalSyntax.singleCode tag (node 0) (v 2) (node 5)).conj
              (NaturalAdditionSyntax.sum (node 0) (node 4) (node 3) (v 3)))))))
  let child := bodyDonorAt evidence (bodyTraceSlots (node 0) (node 1) (v 0) (v 1) (node 4) (v 2))
    (fun i => v ((i.natAdd 4).castAdd 3))
  let result := (programCode.rename (codeSlots (node 0) (v 8) (v 9) (v 10) rootIndex)).conj
    ((programPrefix.rename (prefixSlots (v 5) (v 6) (v 10))).conj
      ((bindingEvaluation universal).rename (existsEvalSlots (node 0) (v 4) (v 3) (v 8))))
  original.conj (child.conj result)

theorem bindingDonorRow_rename (universal : Bool) (evidence : Formula 10) {m l : Nat}
    (node : Fin 6 → Fin m) (v : Fin 11 → Fin m) (rootIndex : Fin m) (r : Fin m → Fin l) :
    (bindingDonorRow universal evidence node v rootIndex).rename r =
      bindingDonorRow universal evidence (r ∘ node) (r ∘ v) (r rootIndex) := by
  simp only [bindingDonorRow, Source.Formula.rename, SyntaxLogicalSyntax.singleCode_rename, successor_rename,
    ProjectSourceCodeSyntax.sourceCode_rename, ProjectCompilerCodeSyntax.compiled_rename, NaturalAdditionSyntax.sum_rename,
    bodyDonorAt_rename, bodyTraceSlots_comp, rename_comp, codeSlots_comp, prefixSlots_comp, existsEvalSlots_comp,
    Function.comp_apply, Function.comp_def]

private def donorExtensionAt (evidence : Formula 10) {m : Nat}
    (node : Fin 6 → Fin m) (len F : Fin m) (code : Fin 4 → Fin m) : Formula m :=
  (bodyDonorAt evidence node code).conj (programPrefix.rename (prefixSlots len F (code 2)))

private theorem donorExtensionAt_rename (evidence : Formula 10) {m l : Nat}
    (node : Fin 6 → Fin m) (len F : Fin m) (code : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (donorExtensionAt evidence node len F code).rename r =
      donorExtensionAt evidence (r ∘ node) (r len) (r F) (r ∘ code) := by
  simp only [donorExtensionAt, Source.Formula.rename, bodyDonorAt_rename, rename_comp, prefixSlots_comp,
    Function.comp_apply]

private def donorExtensionBody (evidence : Formula 10) {m : Nat}
    (node : Fin 6 → Fin m) (seed : Fin 4 → Fin m) : Formula m :=
  (programCode.rename (codeSlots (node 0) (seed 0) (seed 1) (seed 2) (seed 3))).imp
    (existsMany 4 (donorExtensionAt evidence (old 4 ∘ node) (old 4 (seed 1)) (old 4 (seed 2)) (slot 4)))

private theorem donorExtensionBody_rename (evidence : Formula 10) {m l : Nat}
    (node : Fin 6 → Fin m) (seed : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (donorExtensionBody evidence node seed).rename r = donorExtensionBody evidence (r ∘ node) (r ∘ seed) := by
  have nodes : lift 4 r ∘ (old 4 ∘ node) = old 4 ∘ (r ∘ node) := funext (fun j => lift_old 4 r (node j))
  simp only [donorExtensionBody, Source.Formula.rename, rename_comp, codeSlots_comp, existsMany_rename,
    donorExtensionAt_rename, nodes, lift_old, show lift 4 r ∘ slot 4 = slot 4 from funext (lift_slot 4 r),
    Function.comp_apply]

/-- The object induction hypothesis extends any well-formed initial program.
This allows two children to be processed in order on one instruction table. -/
def bodyDonorExtensionTrace (evidence : Formula 10) : Formula 6 :=
  OriginalUniversalBlock.allMany 4 (donorExtensionBody evidence (old 4) (slot 4))

private theorem bodyDonorExtensionTrace_at (evidence : Formula 10) {m : Nat} (node : Fin 6 → Fin m) :
    (bodyDonorExtensionTrace evidence).rename node =
      OriginalUniversalBlock.allMany 4 (donorExtensionBody evidence (old 4 ∘ node) (slot 4)) := by
  have nodes : lift 4 node ∘ (old 4 : Fin 6 → Fin (6+4)) = old 4 ∘ node := funext (lift_old 4 node)
  simp only [bodyDonorExtensionTrace, OriginalUniversalBlock.allMany_rename, donorExtensionBody_rename,
    nodes, show lift 4 node ∘ slot 4 = slot 4 from funext (lift_slot 4 node)]

private theorem with_body_donor_extension (evidence : Formula 10) {m : Nat} {Γ : Context m}
    (zf : ZFContext.Evidence Γ) (node : Fin 6 → Fin m) (seed : Fin 4 → Fin m)
    (extension : Derives Γ ((bodyDonorExtensionTrace evidence).rename node))
    (initial : Derives Γ (programCode.rename (codeSlots (node 0) (seed 0) (seed 1) (seed 2) (seed 3))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt evidence (r ∘ node) code) →
      Derives Δ (programPrefix.rename (prefixSlots (r (seed 1)) (r (seed 2)) (code 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let body := donorExtensionBody evidence (old 4 ∘ node) (slot 4)
  have all : Derives Γ (OriginalUniversalBlock.allMany 4 body) := by
    exact of_eq (bodyDonorExtensionTrace_at evidence node) extension
  have atSeed : Derives Γ (donorExtensionBody evidence node seed) := by
    have nodes : assign 4 seed ∘ (old 4 ∘ node) = node := funext (fun j => assign_old 4 seed (node j))
    simpa only [body, donorExtensionBody_rename, nodes,
      show assign 4 seed ∘ slot 4 = seed from funext (assign_slot 4 seed)] using
      OriginalUniversalBlock.at_many 4 body seed all
  refine NativeProofQuotation.eliminate_objects zf 4
    (fun r v => donorExtensionAt evidence (r ∘ node) (r (seed 1)) (r (seed 2)) v)
    (.impE atSeed initial) out ?_
  intro l Δ r code zf₁ move checked
  exact use r code zf₁ move (.conjL checked) (.conjR checked)

private theorem with_binding_program_extension (universal : Bool) {m : Nat} {Γ : Context m}
    (zf : ZFContext.Evidence Γ) (w i : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (child len F root : Fin m) (typed : Derives Γ (programCode.rename (codeSlots w child len F root)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a len' G root' : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (programCode.rename (codeSlots (r w) a len' G root')) →
      Derives Δ (programPrefix.rename (prefixSlots (r len) (r F) G)) →
      Derives Δ ((bindingEvaluation universal).rename (existsEvalSlots (r w) (r child) (r i) a)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  cases universal
  · refine exists_program_assembly zf w i hw hi child len F root typed out ?_
    intro l Δ r a len' G hZ move code retainedRows evaluate
    exact use r a len' G (r len) hZ move code retainedRows evaluate
  · refine NativeProofQuotation.eliminate_objects zf 4
      (fun r v => forallResultAt (r w) (r child) (r i) (r len) (r F) (v 0) (v 1) (v 2) (v 3))
      (forall_program_source zf w child i len F root hw hi typed) out ?_
    intro l Δ r v hZ move result
    exact use r (v 0) (v 1) (v 2) (v 3) hZ move (.conjL result) (.conjL (.conjR result)) (.conjR (.conjR result))

set_option maxHeartbeats 1500000 in
/-- Extend the current table with the actual bound child, then append the
original quantified parent. The source binder determines its evaluation. -/
theorem with_binding_donor_extension (universal : Bool) (evidence : Formula 10) {m : Nat} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (lower : Derives Γ (bodyTraceBelow (bodyDonorExtensionTrace evidence) w z n))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleCase (if universal then 9 else 10) true w b f n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (seed : Fin 4 → Fin m)
    (initial : Derives Γ (programCode.rename (codeSlots w (seed 0) (seed 1) (seed 2) (seed 3))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (row : Fin 11 → Fin l) (rootIndex : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bindingDonorRow universal evidence (r ∘ bodyTraceSlots w z n b f root) row rootIndex) →
      Derives Δ (.mem (row 3) (r w)) →
      Derives Δ (programPrefix.rename (prefixSlots (r (seed 1)) (r (seed 2)) (row 10))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_compiled_binding universal hZ w z n b f root hw hz actual parsed out ?_
  intro l Δ r x B child i _ zf move raw smaller next childSource childCompiled parentCode hi bind _ _ _ _ _
  let childFrame := bodyTraceSlots (r w) (r z) x B (r f) child
  have low := of_eq (bodyTraceBelow_rename _ _ _ _ r) (move lower)
  have childProof : Derives Δ ((bodyDonorExtensionTrace evidence).rename childFrame) :=
    body_trace_child _ (r w) (r z) (r n) x B (r f) child smaller low childSource childCompiled
  have start : Derives Δ (programCode.rename (codeSlots (r w) (r (seed 0)) (r (seed 1)) (r (seed 2)) (r (seed 3)))) := by
    simpa only [programCode_at_rename] using move initial
  refine with_body_donor_extension evidence zf childFrame (r ∘ seed) childProof start (out.rename r) ?_
  intro k Ξ s slots zf₁ lift certified childPrefix
  let e := s ∘ r
  have fromΓ {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (lift (move p))
  have ω := of_eq (omega_rename _ e) (fromΓ hw)
  have typed : Derives Ξ (programCode.rename (codeSlots (e w) (slots 0) (slots 1) (slots 2) (slots 3))) := .conjL certified
  refine of_eq (rename_comp out r s).symm ?_
  refine with_binding_program_extension universal zf₁ (e w) (s i) ω (lift hi) (slots 0) (slots 1) (slots 2) (slots 3) typed
    (out.rename e) ?_
  intro j Ψ t donor len rows rootIndex zf₂ keep code retained evaluation
  let u := t ∘ e
  let a := t ∘ s
  let row : Fin 11 → Fin j := Fin.addCases (m := 8) (n := 3)
    (Fin.addCases (m := 4) (n := 4) (Fin.cases (a x) (SyntaxAtomSyntax.three (a B) (a child) (a i))) (t ∘ slots))
    (SyntaxAtomSyntax.three donor len rows)
  have carry {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P s t) (keep (lift p))
  have send {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (keep (fromΓ p))
  have donated := of_eq (bodyDonorAt_rename evidence (s ∘ childFrame) slots t) (keep certified)
  have childLayout : (fun i : Fin 4 => row ((i.natAdd 4).castAdd 3)) = t ∘ slots := by
    funext h
    simp only [row, Fin.addCases_left, Fin.addCases_right]
  have supplied : Derives Ψ (bodyDonorAt evidence
      (bodyTraceSlots (u w) (u z) (a x) (a B) (u f) (a child)) (t ∘ slots)) :=
    of_eq (by simp only [Function.comp_def, bodyTraceSlots_comp, childFrame, u, e, a]) donated
  have record : Derives Ψ (bindingDonorRow universal evidence (u ∘ bodyTraceSlots w z n b f root) row rootIndex) := by
    dsimp only [bindingDonorRow]
    rw [childLayout]
    refine .conjI ?_ (.conjI supplied (.conjI code (.conjI retained evaluation)))
    exact .conjI (carry smaller) (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ a) (carry raw))
      (.conjI (of_eq (successor_rename _ _ a) (carry next))
        (.conjI (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ a) (carry childSource))
          (.conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ a) (carry childCompiled))
            (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ a) (carry parentCode))
              (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ a) (carry bind)))))))
  have start' : Derives Ψ (programCode.rename (codeSlots (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using send initial
  have child' : Derives Ψ (programCode.rename (codeSlots (u w) (t (slots 0)) (t (slots 1)) (t (slots 2)) (t (slots 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using keep typed
  have prefix' : Derives Ψ (programPrefix.rename (prefixSlots (u (seed 1)) (u (seed 2)) (t (slots 2)))) := by
    simpa only [programPrefix_at_rename, u, e, Function.comp_apply] using keep childPrefix
  have kept := program_prefix_trans zf₂ (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3))
    (t (slots 0)) (t (slots 1)) (t (slots 2)) (t (slots 3)) rows start' child' prefix' retained
  exact of_eq (rename_comp out e t).symm (use u row rootIndex zf₂ send record (carry hi) kept)

def binaryDonorRow (evidence : Formula 10) (kind : Fin 4) {m : Nat}
    (node : Fin 6 → Fin m) (inputs left right output : Fin 4 → Fin m) : Formula m :=
  let w := node 0
  let b := node 3
  let f := node 4
  let original := (Formula.mem (inputs 0) (node 2)).conj ((Formula.mem (inputs 1) (node 2)).conj
    (((ProjectSourceCodeSyntax.sourceCode w (inputs 0) b f).conj
        (SyntaxLogicalSyntax.binaryCode kind w (inputs 0) (inputs 1) (node 2))).conj
      ((ProjectSourceCodeSyntax.sourceCode w (inputs 1) b f).conj
        ((ProjectCompilerCodeSyntax.compiled w (inputs 0) b (inputs 2)).conj
          ((ProjectCompilerCodeSyntax.compiled w (inputs 1) b (inputs 3)).conj
            (SyntaxLogicalSyntax.binaryCode kind w (inputs 2) (inputs 3) (node 5)))))))
  let child (source code : Fin m) := bodyTraceSlots w (node 1) source b f code
  original.conj ((bodyDonorAt evidence (child (inputs 0) (inputs 2)) left).conj
    ((bodyDonorAt evidence (child (inputs 1) (inputs 3)) right).conj
      ((programCode.rename (codeSlots w (output 0) (output 1) (output 2) (output 3))).conj
        ((programPrefix.rename (prefixSlots (left 1) (left 2) (output 2))).conj
          ((programPrefix.rename (prefixSlots (right 1) (right 2) (output 2))).conj
            ((binaryEvaluation kind).rename (evaluationSlots w (left 0) (right 0) (output 0))))))))

set_option maxHeartbeats 2000000 in
/-- Process the actual left and right children in order, then append the
binary parent. Both source records and the original prefix survive. -/
theorem with_binary_donor_extension (evidence : Formula 10) {m : Nat} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w z n b f root : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (lower : Derives Γ (bodyTraceBelow (bodyDonorExtensionTrace evidence) w z n))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.binaryCase kind w b f n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (seed : Fin 4 → Fin m)
    (initial : Derives Γ (programCode.rename (codeSlots w (seed 0) (seed 1) (seed 2) (seed 3))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (inputs left right output : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (binaryDonorRow evidence kind (r ∘ bodyTraceSlots w z n b f root) inputs left right output) →
      Derives Δ (programPrefix.rename (prefixSlots (r (seed 1)) (r (seed 2)) (output 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_compiled_binary hZ kind w z n b f root hw hz actual parsed out ?_
  intro l Δ r x y X Y zf move hx hy sx sy cx cy rawHead parent _
  let leftNode := bodyTraceSlots (r w) (r z) x (r b) (r f) X
  let rightNode := bodyTraceSlots (r w) (r z) y (r b) (r f) Y
  have low := of_eq (bodyTraceBelow_rename _ _ _ _ r) (move lower)
  have leftTrace : Derives Δ ((bodyDonorExtensionTrace evidence).rename leftNode) :=
    body_trace_child _ (r w) (r z) (r n) x (r b) (r f) X hx low sx cx
  have rightTrace : Derives Δ ((bodyDonorExtensionTrace evidence).rename rightNode) :=
    body_trace_child _ (r w) (r z) (r n) y (r b) (r f) Y hy low sy cy
  have start : Derives Δ (programCode.rename (codeSlots (r w) (r (seed 0)) (r (seed 1)) (r (seed 2)) (r (seed 3)))) := by
    simpa only [programCode_at_rename] using move initial
  refine with_body_donor_extension evidence zf leftNode (r ∘ seed) leftTrace start (out.rename r) ?_
  intro k Ξ s L zf₁ lift leftProof leftPrefix
  let e := s ∘ r
  have fromΓ {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (lift (move p))
  have leftTyped : Derives Ξ (programCode.rename (codeSlots (e w) (L 0) (L 1) (L 2) (L 3))) := .conjL leftProof
  refine of_eq (rename_comp out r s).symm ?_
  refine with_body_donor_extension evidence zf₁ (s ∘ rightNode) L
    (of_eq (rename_comp _ rightNode s) (lift rightTrace)) leftTyped (out.rename e) ?_
  intro h Ω t R zf₂ carry rightProof rightPrefix
  let v := t ∘ e
  have send {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (carry (fromΓ p))
  have leftHere : Derives Ω (programCode.rename (codeSlots (v w) (t (L 0)) (t (L 1)) (t (L 2)) (t (L 3)))) := by
    simpa only [programCode_at_rename, v, Function.comp_apply] using carry leftTyped
  have rightHere : Derives Ω (programCode.rename (codeSlots (v w) (R 0) (R 1) (R 2) (R 3))) := .conjL rightProof
  have initialHere : Derives Ω (programCode.rename (codeSlots (v w) (v (seed 0)) (v (seed 1)) (v (seed 2)) (v (seed 3)))) := by
    simpa only [programCode_at_rename, v, Function.comp_apply] using send initial
  have initialToLeft : Derives Ω (programPrefix.rename (prefixSlots (v (seed 1)) (v (seed 2)) (t (L 2)))) := by
    simpa only [programPrefix_at_rename, v, e, Function.comp_apply] using carry leftPrefix
  have initialToRight := program_prefix_trans zf₂ (v w) (v (seed 0)) (v (seed 1)) (v (seed 2)) (v (seed 3))
    (t (L 0)) (t (L 1)) (t (L 2)) (t (L 3)) (R 2) initialHere leftHere initialToLeft rightPrefix
  refine of_eq (rename_comp out e t).symm ?_
  refine binary_program_assembly zf₂ kind (v w) (of_eq (omega_rename _ v) (send hw))
    (t (L 0)) (R 0) (t (L 1)) (t (L 2)) (t (L 3)) (R 1) (R 2) (R 3)
    leftHere rightHere rightPrefix (out.rename v) ?_
  intro j Ψ q donor len rows rootIndex zf₃ keep code keepsLeft keepsRight evaluation
  let u := q ∘ v
  let a := q ∘ t
  let b' := a ∘ s
  let inputs : Fin 4 → Fin j := Fin.cases (b' x) (SyntaxAtomSyntax.three (b' y) (b' X) (b' Y))
  let output : Fin 4 → Fin j := Fin.cases donor (SyntaxAtomSyntax.three len rows rootIndex)
  have forward {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P v q) (keep (send p))
  have fromLeft {P : Formula k} (p : Derives Ξ P) := of_eq (rename_comp P t q) (keep (carry p))
  have fromBase {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P s a) (fromLeft (lift p))
  have left' : Derives Ψ (bodyDonorAt evidence
      (bodyTraceSlots (u w) (u z) (b' x) (u b) (u f) (b' X)) (a ∘ L)) := by
    have moved := of_eq (bodyDonorAt_rename evidence (s ∘ leftNode) L a) (fromLeft leftProof)
    exact of_eq (congrArg (fun node => bodyDonorAt evidence node (a ∘ L))
      (bodyTraceSlots_comp b' (r w) (r z) x (r b) (r f) X)) moved
  have right' : Derives Ψ (bodyDonorAt evidence
      (bodyTraceSlots (u w) (u z) (b' y) (u b) (u f) (b' Y)) (q ∘ R)) := by
    have moved := of_eq (bodyDonorAt_rename evidence (t ∘ (s ∘ rightNode)) R q) (keep rightProof)
    exact of_eq (congrArg (fun node => bodyDonorAt evidence node (q ∘ R))
      (bodyTraceSlots_comp b' (r w) (r z) y (r b) (r f) Y)) moved
  have record : Derives Ψ (binaryDonorRow evidence kind (u ∘ bodyTraceSlots w z n b f root) inputs (a ∘ L) (q ∘ R) output) := by
    dsimp only [binaryDonorRow]
    refine .conjI ?_ (.conjI left' (.conjI right' (.conjI code (.conjI keepsLeft (.conjI keepsRight evaluation)))))
    exact .conjI (fromBase hx) (.conjI (fromBase hy)
      (.conjI (.conjI (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ b') (fromBase sx))
          (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ b') (fromBase rawHead)))
        (.conjI (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ b') (fromBase sy))
          (.conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ b') (fromBase cx))
            (.conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ b') (fromBase cy))
              (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ b') (fromBase parent)))))))
  have start' : Derives Ψ (programCode.rename (codeSlots (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using keep initialHere
  have endRight : Derives Ψ (programCode.rename (codeSlots (u w) (q (R 0)) (q (R 1)) (q (R 2)) (q (R 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using keep rightHere
  have retainedRows : Derives Ψ (programPrefix.rename (prefixSlots (u (seed 1)) (u (seed 2)) (q (R 2)))) := by
    simpa only [programPrefix_at_rename, u, Function.comp_apply] using keep initialToRight
  have stayed := program_prefix_trans zf₃ (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3))
    (q (R 0)) (q (R 1)) (q (R 2)) (q (R 3)) rows start' endRight retainedRows keepsRight
  exact of_eq (rename_comp out v q).symm (use u inputs (a ∘ L) (q ∘ R) output zf₃ forward record stayed)

def negationDonorRow (evidence : Formula 10) {m : Nat}
    (node : Fin 6 → Fin m) (source compiled : Fin m) (child output : Fin 4 → Fin m) (instruction : Fin m) : Formula m :=
  let w := node 0
  let b := node 3
  let original := (Formula.mem source (node 2)).conj
    (((ProjectSourceCodeSyntax.sourceCode w source b (node 4)).conj
        (SyntaxLogicalSyntax.singleCode 4 w source (node 2))).conj
      ((ProjectCompilerCodeSyntax.compiled w source b compiled).conj
        (SyntaxLogicalSyntax.singleCode 4 w compiled (node 5))))
  original.conj ((bodyDonorAt evidence (bodyTraceSlots w (node 1) source b (node 4) compiled) child).conj
    ((programCode.rename (codeSlots w (output 0) (output 1) (output 2) (output 3))).conj
      ((programPrefix.rename (prefixSlots (child 1) (child 2) (output 2))).conj
        ((programInstruction 2).rename (codeSlots (child 3) (output 3) (output 2) (child 3) instruction)))))

private theorem donor_root_mem {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w a len F k : Fin m) (typed : Derives Γ (programCode.rename (codeSlots w a len F k))) :
    Derives Γ (.mem k len) := by
  let law : Formula 5 := programCode.imp (.mem 4 2)
  have native : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (Project.FirstOrderSemantics.reduct M).mem _).mpr
    intro v input
    have layout : codeSlots (v 0) (v 1) (v 2) (v 3) (v 4) = v := by
      funext i
      refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) i
    exact ((program_code_realizes hM (v 0) (v 1) (v 2) (v 3) (v 4)).mp (layout.symm ▸ input)).2.2
  have proof := specialize_native zf w law (codeSlots w a len F k) native
  exact .impE proof typed

set_option maxHeartbeats 1500000 in
/-- The original negation appends NOR with both inputs at the same child
root. Its instruction and both prefix proofs remain on the same table. -/
theorem with_negation_donor_extension (evidence : Formula 10) {m : Nat} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z n b f root : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (lower : Derives Γ (bodyTraceBelow (bodyDonorExtensionTrace evidence) w z n))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleCase 4 false w b f n))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root))
    (seed : Fin 4 → Fin m)
    (initial : Derives Γ (programCode.rename (codeSlots w (seed 0) (seed 1) (seed 2) (seed 3))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (source compiled : Fin l) (child output : Fin 4 → Fin l)
      (instruction : Fin l), ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (negationDonorRow evidence (r ∘ bodyTraceSlots w z n b f root) source compiled child output instruction) →
      Derives Δ (programPrefix.rename (prefixSlots (r (seed 1)) (r (seed 2)) (output 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_compiled_neg hZ w z n b f root hw hz actual parsed out ?_
  intro l Δ r source compiled zf move smaller atSource atCompiled rawHead atParent _
  let childNode := bodyTraceSlots (r w) (r z) source (r b) (r f) compiled
  have low := of_eq (bodyTraceBelow_rename _ _ _ _ r) (move lower)
  have trace : Derives Δ ((bodyDonorExtensionTrace evidence).rename childNode) :=
    body_trace_child _ (r w) (r z) (r n) source (r b) (r f) compiled smaller low atSource atCompiled
  have start : Derives Δ (programCode.rename (codeSlots (r w) (r (seed 0)) (r (seed 1)) (r (seed 2)) (r (seed 3)))) := by
    simpa only [programCode_at_rename] using move initial
  refine with_body_donor_extension evidence zf childNode (r ∘ seed) trace start (out.rename r) ?_
  intro k Ξ s C zf₁ lift childProof firstPrefix
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (lift (move p))
  have typed : Derives Ξ (programCode.rename (codeSlots (e w) (C 0) (C 1) (C 2) (C 3))) := .conjL childProof
  have rootMem := donor_root_mem zf₁ (e w) (C 0) (C 1) (C 2) (C 3) typed
  have append := append_nor_source zf₁ (e w) (C 3) (C 0) (C 1) (C 2) (C 3)
    (of_eq (omega_rename _ e) (pass hw)) rootMem typed
  refine of_eq (rename_comp out r s).symm ?_
  refine with_appended_program zf₁ 2 (e w) (C 3) (C 1) (C 2) (C 3) append (out.rename e) ?_
  intro j Ψ t a len G op zf₂ keep code operation retained
  let u := t ∘ e
  let e' := t ∘ s
  let result : Fin 4 → Fin j := Fin.cases a (SyntaxAtomSyntax.three len G (t (C 1)))
  have carry {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P s t) (keep (lift p))
  have send {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (keep (pass p))
  have movedChild : Derives Ψ (bodyDonorAt evidence
      (bodyTraceSlots (u w) (u z) (e' source) (u b) (u f) (e' compiled)) (t ∘ C)) :=
    of_eq (by simp only [bodyDonorAt_rename, Function.comp_def, bodyTraceSlots_comp, childNode, u, e, e']) (keep childProof)
  have saved : Derives Ψ
      (negationDonorRow evidence (u ∘ bodyTraceSlots w z n b f root) (e' source) (e' compiled) (t ∘ C) result op) := by
    dsimp only [negationDonorRow]
    exact .conjI (.conjI (carry smaller)
      (.conjI (.conjI (of_eq (ProjectSourceCodeSyntax.sourceCode_rename _ _ _ _ e') (carry atSource))
          (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e') (carry rawHead)))
        (.conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e') (carry atCompiled))
          (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e') (carry atParent)))))
      (.conjI movedChild (.conjI code (.conjI retained operation)))
  have start' : Derives Ψ (programCode.rename (codeSlots (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using send initial
  have child' : Derives Ψ (programCode.rename (codeSlots (u w) (t (C 0)) (t (C 1)) (t (C 2)) (t (C 3)))) := by
    simpa only [programCode_at_rename, u, Function.comp_apply] using keep typed
  have first' : Derives Ψ (programPrefix.rename (prefixSlots (u (seed 1)) (u (seed 2)) (t (C 2)))) := by
    simpa only [programPrefix_at_rename, u, e, Function.comp_apply] using keep firstPrefix
  have stayed := program_prefix_trans zf₂ (u w) (u (seed 0)) (u (seed 1)) (u (seed 2)) (u (seed 3))
    (t (C 0)) (t (C 1)) (t (C 2)) (t (C 3)) G start' child' first' retained
  exact of_eq (rename_comp out e t).symm (use u (e' source) (e' compiled) (t ∘ C) result op zf₂ send saved stayed)

private def localDonorChild : Formula 10 := .equal 0 0

private theorem donor_child_at_program {m : Nat} {Γ : Context m}
    (evidence : Formula 10) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (child : Derives Γ (bodyDonorAt evidence node code)) :
    Derives Γ (bodyDonorAt localDonorChild node code) :=
  .conjI (.conjL child) (.eqRefl (Fin.addCases node code 0))

private def localBinaryDonorRow (kind : Fin 4) {m : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 12 → Fin m) : Formula m :=
  binaryDonorRow localDonorChild kind node (fun j => v (j.castAdd 8))
    (fun j => v ((j.castAdd 4).natAdd 4)) (fun j => v ((j.natAdd 4).natAdd 4)) output

private theorem localBinaryDonorRow_rename (kind : Fin 4) {m l : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 12 → Fin m) (r : Fin m → Fin l) :
    (localBinaryDonorRow kind node output v).rename r =
      localBinaryDonorRow kind (r ∘ node) (r ∘ output) (r ∘ v) := by
  simp only [localBinaryDonorRow, binaryDonorRow, Source.Formula.rename, bodyDonorAt_rename,
    bodyTraceSlots_comp, ProjectSourceCodeSyntax.sourceCode_rename, ProjectCompilerCodeSyntax.compiled_rename,
    SyntaxLogicalSyntax.binaryCode_rename, rename_comp, codeSlots_comp, prefixSlots_comp, evaluationSlots_comp,
    Function.comp_def]

private def localNegationDonorRow {m : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  negationDonorRow localDonorChild node (v 0) (v 1)
    (fun j => v ((j.castAdd 1).natAdd 2)) output (v (Fin.last 6))

private theorem negationDonorRow_rename (evidence : Formula 10) {m l : Nat} (node : Fin 6 → Fin m)
    (source compiled : Fin m) (child output : Fin 4 → Fin m) (instruction : Fin m) (r : Fin m → Fin l) :
    (negationDonorRow evidence node source compiled child output instruction).rename r =
      negationDonorRow evidence (r ∘ node) (r source) (r compiled) (r ∘ child) (r ∘ output) (r instruction) := by
  simp only [negationDonorRow, Source.Formula.rename, bodyDonorAt_rename,
    bodyTraceSlots_comp, ProjectSourceCodeSyntax.sourceCode_rename, ProjectCompilerCodeSyntax.compiled_rename,
    SyntaxLogicalSyntax.singleCode_rename, rename_comp, codeSlots_comp, prefixSlots_comp, Function.comp_def]

private theorem localNegationDonorRow_rename {m l : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (localNegationDonorRow node output v).rename r = localNegationDonorRow (r ∘ node) (r ∘ output) (r ∘ v) := by
  simp only [localNegationDonorRow, negationDonorRow_rename, Function.comp_apply] <;> rfl

private def localBindingSlots {m : Nat} (v : Fin 8 → Fin m) (output : Fin 4 → Fin m) : Fin 11 → Fin m :=
  Fin.addCases (m := 8) (n := 3) v (fun j => output j.castSucc)

def localBindingDonorRow (universal : Bool) {m : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 8 → Fin m) : Formula m :=
  bindingDonorRow universal localDonorChild node (localBindingSlots v output) (output 3)

theorem localBindingDonorRow_rename (universal : Bool) {m l : Nat} (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (localBindingDonorRow universal node output v).rename r =
      localBindingDonorRow universal (r ∘ node) (r ∘ output) (r ∘ v) := by
  have slots : r ∘ localBindingSlots v output = localBindingSlots (r ∘ v) (r ∘ output) := by
    funext j
    refine Fin.addCases (m := 8) (n := 3) (fun _ => ?_) (fun _ => ?_) j <;>
      simp only [localBindingSlots, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  simp only [localBindingDonorRow, bindingDonorRow_rename, slots, Function.comp_apply]

private def negationDonorFields {m : Nat} (source compiled : Fin m) (child : Fin 4 → Fin m)
    (instruction : Fin m) : Fin 7 → Fin m :=
  Fin.addCases (m := 2) (n := 5) (SyntaxAtomSyntax.two source compiled) (Fin.lastCases instruction child)

private theorem negation_donor_operands {m : Nat} (source compiled : Fin m) (child : Fin 4 → Fin m)
    (instruction : Fin m) :
    (fun j => negationDonorFields source compiled child instruction ((j.castAdd 1).natAdd 2)) = child := by
  funext j
  simp only [negationDonorFields, Fin.addCases_right]
  change Fin.lastCases instruction child j.castSucc = child j
  simp only [Fin.lastCases_castSucc]

private theorem local_negation_donor_record {m : Nat} {Γ : Context m}
    (evidence : Formula 10) (node : Fin 6 → Fin m) (source compiled : Fin m)
    (child output : Fin 4 → Fin m) (instruction : Fin m)
    (checked : Derives Γ (negationDonorRow evidence node source compiled child output instruction)) :
    Derives Γ (localNegationDonorRow node output (negationDonorFields source compiled child instruction)) := by
  let fields := negationDonorFields source compiled child instruction
  have localRow : Derives Γ (negationDonorRow localDonorChild node source compiled child output instruction) :=
    .conjI (.conjL checked) (.conjI (donor_child_at_program evidence _ _ (.conjL (.conjR checked)))
      (.conjR (.conjR checked)))
  change Derives Γ (localNegationDonorRow node output fields)
  have first : fields 0 = source := rfl
  have second : fields 1 = compiled := rfl
  have last : fields (Fin.last 6) = instruction := rfl
  have operands : (fun j => fields ((j.castAdd 1).natAdd 2)) = child :=
    negation_donor_operands source compiled child instruction
  simpa only [localNegationDonorRow, first, second, operands, last] using localRow

private def bindingDonorOutput {m : Nat} (v : Fin 11 → Fin m) (rootIndex : Fin m) : Fin 4 → Fin m :=
  Fin.cases (v 8) (SyntaxAtomSyntax.three (v 9) (v 10) rootIndex)

private theorem local_binding_donor_record {m : Nat} {Γ : Context m}
    (evidence : Formula 10) (universal : Bool) (node : Fin 6 → Fin m) (v : Fin 11 → Fin m) (rootIndex : Fin m)
    (checked : Derives Γ (bindingDonorRow universal evidence node v rootIndex)) :
    Derives Γ (localBindingDonorRow universal node (bindingDonorOutput v rootIndex) (fun j => v (j.castAdd 3))) := by
  let output := bindingDonorOutput v rootIndex
  let fields : Fin 8 → Fin m := fun j => v (j.castAdd 3)
  have localRow : Derives Γ (bindingDonorRow universal localDonorChild node v rootIndex) :=
    .conjI (.conjL checked) (.conjI (donor_child_at_program evidence _ _ (.conjL (.conjR checked)))
      (.conjR (.conjR checked)))
  have slots : localBindingSlots fields output = v := by
    funext j
    refine Fin.addCases (m := 8) (n := 3) (fun _ => ?_) (fun k => ?_) j
    · simp only [localBindingSlots, fields, Fin.addCases_left]
    · refine Fin.cases rfl (Fin.cases rfl (fun t => ?_)) k
      have onlyIndex : t = (0 : Fin 1) := Subsingleton.elim _ _
      rw [onlyIndex]
      rfl
  change Derives Γ (localBindingDonorRow universal node output fields)
  simpa only [localBindingDonorRow, slots, show output 3 = rootIndex from rfl] using localRow

set_option maxHeartbeats 950000 in
private theorem with_filter_donor_extension {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (evidence : Formula 10)
    (w z scope matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (origin : Derives Γ (.ex ((ProjectSourceCodeSyntax.sourceCode w.castSucc (Fin.last m) scope.castSucc z.castSucc).conj
      (ProjectCompilerCodeSyntax.compiled w.castSucc (Fin.last m) scope.castSucc matrix.castSucc))))
    (all : Derives Γ (.all (bodyTraceCovered (bodyDonorExtensionTrace evidence)
      w.castSucc z.castSucc (Fin.last m))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw : Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt evidence
        (bodyTraceSlots (r w) (r z) raw (r scope) (r z) (r matrix)) code) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_filter_body_trace hZ (bodyDonorExtensionTrace evidence) w z scope matrix origin all out ?_
  intro l Δ r raw zf move extension
  let node := bodyTraceSlots (r w) (r z) raw (r scope) (r z) (r matrix)
  refine NativeProofQuotation.eliminate_objects zf 4
    (fun s seed => programCode.rename (codeSlots (s (r w)) (seed 0) (seed 1) (seed 2) (seed 3)))
    (donor_seed_exists zf (r w) (r z) (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)))
    (out.rename r) ?_
  intro k Ξ s seed zf₁ shift initial
  let e := s ∘ r
  have send {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P r s) (shift (move proof))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_body_donor_extension evidence zf₁ (s ∘ node) seed
    (of_eq (rename_comp _ node s) (shift extension)) initial (out.rename e) ?_
  intro p Θ t code zf₂ keep witness _
  let u := t ∘ e
  have carry {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P e t) (keep (send proof))
  have aligned : Derives Θ (bodyDonorAt evidence
      (bodyTraceSlots (u w) (u z) (t (s raw)) (u scope) (u z) (u matrix)) code) :=
    of_eq (congrArg (fun args => bodyDonorAt evidence args code)
      (bodyTraceSlots_comp (t ∘ s) (r w) (r z) raw (r scope) (r z) (r matrix))) witness
  exact of_eq (rename_comp out e t).symm (use u (t (s raw)) code zf₂ carry aligned)

private def donorHistoryTuple : (n : Nat) → {m : Nat} → (Fin (n+1) → Fin m) → Fin m → Formula m
  | 0, _, fields, pack => .equal pack (fields 0)
  | n+1, m, fields, pack => .ex
      ((PairSyntax.ordered pack.castSucc (fields 0).castSucc (Fin.last m)).conj
        (donorHistoryTuple n (fun i => (fields i.succ).castSucc) (Fin.last m)))

private theorem donorHistoryTuple_rename (n : Nat) {m l : Nat} (fields : Fin (n+1) → Fin m)
    (pack : Fin m) (r : Fin m → Fin l) :
    (donorHistoryTuple n fields pack).rename r = donorHistoryTuple n (r ∘ fields) (r pack) := by
  induction n generalizing m l with
  | zero => rfl
  | succ n ih =>
      simp only [donorHistoryTuple, Source.Formula.rename, PairSyntax.ordered_rename, ih,
        Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def]

private theorem donor_history_tuple_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} (n : Nat) {m : Nat}
    (v : Fin m → M.Carrier .set) (fields : Fin (n+1) → Fin m) (pack : Fin m) :
    let N := Project.FirstOrderSemantics.reduct M
    Formula.Realize N.mem v (donorHistoryTuple n fields pack) ↔
      InnerModel.Rt_tuple_d (M := N) (v ∘ fields) (v pack) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      let N := Project.FirstOrderSemantics.reduct M
      change (∃ tail, Formula.Realize N.mem (Fin.lastCases tail v)
        (PairSyntax.ordered pack.castSucc (fields 0).castSucc (Fin.last m)) ∧
        Formula.Realize N.mem (Fin.lastCases tail v)
          (donorHistoryTuple n (fun i => (fields i.succ).castSucc) (Fin.last m))) ↔
        ∃ tail, KPair_d N (v pack) (v (fields 0)) tail ∧
          InnerModel.Rt_tuple_d (M := N) (fun i => v (fields i.succ)) tail
      refine exists_congr fun tail => and_congr ?_ ?_
      · simpa only [N, KPair_d, Pair_d, SetTheory.Structure.IsSingletonOf, PureKuratowski.Code,
          PureKuratowski.Pair, PureKuratowski.Single, PureModel.membership, Project.FirstOrderSemantics.reduct,
          Fin.lastCases_last, Fin.lastCases_castSucc] using
          (KuratowskiZF.source_code (M := M) (Fin.lastCases tail v) pack.castSucc (fields 0).castSucc (Fin.last m))
      · have values : Fin.lastCases tail v ∘ (fun i : Fin (n+1) => (fields i.succ).castSucc) =
            fun i => v (fields i.succ) := by
          funext i
          simp only [Function.comp_apply, Fin.lastCases_castSucc]
        simpa only [N, values, Fin.lastCases_last] using
          ih (Fin.lastCases tail v) (fun i => (fields i.succ).castSucc) (Fin.last m)

private def donorTupleExists (n : Nat) : Formula (n+1) :=
  .ex (donorHistoryTuple n Fin.castSucc (Fin.last (n+1)))

private theorem donor_tuple_exists_native (n : Nat) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (donorTupleExists n).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := Project.FirstOrderSemantics.reduct M
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v
  obtain ⟨pack, encoded⟩ := InnerModel.rt_tuple_exists_l
    (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) v
  refine ⟨pack, (donor_history_tuple_realizes n (Fin.lastCases pack v) Fin.castSucc (Fin.last (n+1))).mpr ?_⟩
  have values : Fin.lastCases pack v ∘ Fin.castSucc = v := by
    funext i
    simp only [Function.comp_apply, Fin.lastCases_castSucc]
  simpa only [values, Fin.lastCases_last] using encoded

/-- The record retains the actual source node and the four fields of its
donor program. Its tuple uses the existing constructible separation codec. -/
def donorHistoryRecord {m : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (pack : Fin m) : Formula m :=
  donorHistoryTuple 9 (fun i => Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node code i) pack

theorem donorHistoryRecord_rename {m l : Nat} (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (pack : Fin m) (r : Fin m → Fin l) :
    (donorHistoryRecord node code pack).rename r = donorHistoryRecord (r ∘ node) (r ∘ code) (r pack) := by
  simp only [donorHistoryRecord, donorHistoryTuple_rename]
  apply congrArg (fun fields => donorHistoryTuple 9 fields (r pack))
  funext i
  refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) i <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply]

theorem with_donor_history_record {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (pack : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryRecord (r ∘ node) (r ∘ code) pack) → Derives Δ (out.rename r)) : Derives Γ out := by
  let fields : Fin 10 → Fin m := fun i => Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node code i
  have existsRecord : Derives Γ (.ex (donorHistoryRecord (Fin.castSucc ∘ node) (Fin.castSucc ∘ code) (Fin.last m))) := by
    have raw := specialize_native zf (node 0) (donorTupleExists 9) fields (donor_tuple_exists_native 9)
    have align : (fun i => (fields i).castSucc) =
        (fun i => Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin (m+1))
          (Fin.castSucc ∘ node) (Fin.castSucc ∘ code) i) := by
      funext i
      refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) i <;>
        simp only [fields, Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    have shaped : Derives Γ (.ex (donorHistoryTuple 9 (fun i => (fields i).castSucc) (Fin.last m))) := by
      simpa only [donorTupleExists, Source.Formula.rename, donorHistoryTuple_rename, Source.Formula.liftRen,
        Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_def] using raw
    exact of_eq (congrArg (fun inputs => Formula.ex (donorHistoryTuple 9 inputs (Fin.last m))) align) shaped
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r v => donorHistoryRecord (r ∘ node) (r ∘ code) (v 0)) existsRecord out ?_
  intro l Δ r v hZ move encoded
  exact use r (v 0) hZ move encoded

def donorHistoryJoin {m : Nat} (history left right pack : Fin m) : Formula m :=
  let row := Fin.last m
  .all ((Formula.mem row history.castSucc).iff
    (((Formula.mem row left.castSucc).disj (.mem row right.castSucc)).disj (.equal row pack.castSucc)))

/-- Append the actual parent row to the union of its child histories.
The object universal identifies the origin of every record in the result. -/
theorem with_donor_history_join {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (left right : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (pack history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryRecord (r ∘ node) (r ∘ code) pack) →
      Derives Δ (donorHistoryJoin history (r left) (r right) pack) →
      Derives Δ (.mem pack history) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_donor_history_record zf node code out ?_
  intro l Δ r pack zf₁ move record
  refine NativeProofQuotation.eliminate_objects zf₁ 1
    (fun s v => BinaryUnionSyntax.joined (v 0) (s (r left)) (s (r right)))
    (BinaryUnionSyntax.exists_joined zf₁ (r left) (r right)) (out.rename r) ?_
  intro k Ξ s v zf₂ lift joined
  let e := s ∘ r
  have fromΓ {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (lift (move p))
  have ax := (ZFContext.arithmetic zf₂).base
  have inserted := InsertExistence.exists_insert (v 0) (s pack) ax.pairing ax.union
  refine of_eq (rename_comp out r s).symm ?_
  refine NativeProofQuotation.eliminate_objects zf₂ 1
    (fun t witnesses => InsertSyntax.insert (witnesses 0) (t (v 0)) (t (s pack)))
    inserted (out.rename e) ?_
  intro j Ψ t witnesses zf₃ keep added
  let u := t ∘ e
  let shift := t ∘ s
  have send {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (keep (fromΓ p))
  have carried := of_eq (donorHistoryRecord_rename _ _ _ shift) (of_eq (rename_comp _ s t) (keep (lift record)))
  have both := of_eq (BinaryUnionSyntax.joined_rename _ _ _ t) (keep joined)
  have member := InsertLogic.new_member (witnesses 0) (t (v 0)) (shift pack) added
  have exhaustive : Derives Ψ (donorHistoryJoin (witnesses 0) (u left) (u right) (shift pack)) := by
    apply Derives.allI
    let row := Fin.last j
    have liftedUnion := of_eq (BinaryUnionSyntax.joined_rename _ _ _ Fin.castSucc) (Derives.rename Fin.castSucc both)
    have liftedInsert := of_eq (InsertSyntax.insert_rename _ _ _ Fin.castSucc) (Derives.rename Fin.castSucc added)
    exact ProjectSourceTypeLocalTransfer.iff_trans
      (InsertSyntax.insert_at (witnesses 0).castSucc (t (v 0)).castSucc (shift pack).castSucc row liftedInsert)
      (ProjectSourceTypeLocalTransfer.disj_congr
        (BinaryUnionSyntax.at_point (t (v 0)).castSucc (u left).castSucc (u right).castSucc row liftedUnion)
        (ProjectSourceTypeLocalTransfer.iff_refl (.equal row (shift pack).castSucc)))
  exact of_eq (rename_comp out e t).symm (use u (shift pack) (witnesses 0) zf₃ send carried exhaustive member)

private theorem donor_history_join_at {m : Nat} {Γ : Context m}
    (history left right pack point : Fin m)
    (join : Derives Γ (donorHistoryJoin history left right pack)) :
    Derives Γ ((Formula.mem point history).iff
      (((Formula.mem point left).disj (.mem point right)).disj (.equal point pack))) := by
  simpa only [donorHistoryJoin, Formula.instantiate, Source.Formula.rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using (Derives.allE point join)

private theorem donorHistoryJoin_rename {m l : Nat} (history left right pack : Fin m) (r : Fin m → Fin l) :
    (donorHistoryJoin history left right pack).rename r =
      donorHistoryJoin (r history) (r left) (r right) (r pack) := by
  simp only [donorHistoryJoin, Source.Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem donor_history_child_subsets {m : Nat} {Γ : Context m}
    (history left right pack : Fin m) (join : Derives Γ (donorHistoryJoin history left right pack)) :
    Derives Γ (RestrictionSyntax.subset left history) ∧ Derives Γ (RestrictionSyntax.subset right history) := by
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let x := Fin.last m
  have moved := of_eq (donorHistoryJoin_rename history left right pack r) (.rename r join)
  have fold := Derives.conjR (donor_history_join_at (r history) (r left) (r right) (r pack) x moved)
  constructor
  · exact .allI (.impI (.impE (add fold _) (.disjL (.disjL (.hyp (Or.inl rfl))))))
  · exact .allI (.impI (.impE (add fold _) (.disjL (.disjR (.hyp (Or.inl rfl))))))

private theorem donor_history_subset_trans {m : Nat} {Γ : Context m} (a b c : Fin m)
    (first : Derives Γ (RestrictionSyntax.subset a b)) (second : Derives Γ (RestrictionSyntax.subset b c)) :
    Derives Γ (RestrictionSyntax.subset a c) := by
  apply Derives.allI
  apply Derives.impI
  let M := Formula.mem (Fin.last m) a.castSucc
  have firstAt := RestrictionSyntax.subset_at a.castSucc b.castSucc (Fin.last m)
    (of_eq (RestrictionSyntax.subset_rename a b Fin.castSucc) (under first M))
  have secondAt := RestrictionSyntax.subset_at b.castSucc c.castSucc (Fin.last m)
    (of_eq (RestrictionSyntax.subset_rename b c Fin.castSucc) (under second M))
  exact .impE secondAt (.impE firstAt (.hyp (Or.inl rfl)))

private def donorHistoryRows {m : Nat} (entry : Formula 2) (history containing : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) history.castSucc).imp
    (entry.rename (SyntaxAtomSyntax.two containing.castSucc (Fin.last m))))

private theorem donorHistoryRows_rename {m l : Nat} (entry : Formula 2) (history containing : Fin m)
    (r : Fin m → Fin l) :
    (donorHistoryRows entry history containing).rename r = donorHistoryRows entry (r history) (r containing) := by
  simp only [donorHistoryRows, Source.Formula.rename, rename_comp, SyntaxAtomSyntax.two_map,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Each record remains valid in every containing history. Membership
premises of a record can therefore be used after merging sibling histories. -/
def donorHistoryChecked {m : Nat} (entry : Formula 2) (history : Fin m) : Formula m :=
  .all ((RestrictionSyntax.subset history.castSucc (Fin.last m)).imp
    (donorHistoryRows entry history.castSucc (Fin.last m)))

derive_rename donorHistoryChecked {m l : Nat} (entry : Formula 2) (history : Fin m) (r : Fin m → Fin l) by
  simp only [donorHistoryChecked, Source.Formula.rename, RestrictionSyntax.subset_rename, donorHistoryRows_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem donor_history_checked_at {m : Nat} {Γ : Context m} (entry : Formula 2)
    (history containing point : Fin m)
    (checked : Derives Γ (donorHistoryChecked entry history))
    (inside : Derives Γ (RestrictionSyntax.subset history containing)) :
    Derives Γ ((Formula.mem point history).imp (entry.rename (SyntaxAtomSyntax.two containing point))) := by
  have rows : Derives Γ ((RestrictionSyntax.subset history containing).imp
      (donorHistoryRows entry history containing)) := by
    have atContaining := Derives.allE containing checked
    simpa only [donorHistoryChecked, Formula.instantiate, Source.Formula.rename, RestrictionSyntax.subset_rename,
      donorHistoryRows_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using atContaining
  have atPoint := Derives.allE point (Derives.impE rows inside)
  simpa only [donorHistoryRows, Formula.instantiate, Source.Formula.rename, rename_comp, SyntaxAtomSyntax.two_map,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using atPoint

private theorem donor_row_replace {m : Nat} {Γ : Context m} (entry : Formula 2) (containing oldRow newRow : Fin m)
    (same : Derives Γ (.equal oldRow newRow))
    (checked : Derives Γ (entry.rename (SyntaxAtomSyntax.two containing oldRow))) :
    Derives Γ (entry.rename (SyntaxAtomSyntax.two containing newRow)) := by
  let E := entry.rename (SyntaxAtomSyntax.two containing.castSucc (Fin.last m))
  have original : Derives Γ (E.instantiate oldRow) := by
    simpa only [E, Formula.instantiate, rename_comp, SyntaxAtomSyntax.two_map,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using checked
  have moved := Derives.eqSubst E same original
  simpa only [E, Formula.instantiate, rename_comp, SyntaxAtomSyntax.two_map,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using moved

open FormulaCodeCaseLogic in
set_option maxHeartbeats 950000 in
theorem donor_history_check_join {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (entry : Formula 2)
    (history left right pack : Fin m) (join : Derives Γ (donorHistoryJoin history left right pack))
    (leftChecked : Derives Γ (donorHistoryChecked entry left))
    (rightChecked : Derives Γ (donorHistoryChecked entry right))
    (root : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (containing : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (RestrictionSyntax.subset (r history) containing) →
      Derives Δ (entry.rename (SyntaxAtomSyntax.two containing (r pack)))) :
    Derives Γ (donorHistoryChecked entry history) := by
  apply Derives.allI
  apply Derives.impI
  apply Derives.allI
  apply Derives.impI
  let r (j : Fin m) := j.castSucc.castSucc
  let whole := (Fin.last m).castSucc
  let p := Fin.last (m+1)
  let E := RestrictionSyntax.subset history.castSucc (Fin.last m)
  let M := Formula.mem p (r history)
  let Δ := Context.add M (Context.image Formula.raise (Context.add E (Context.image Formula.raise Γ)))
  have move {P : Formula m} (proof : Derives Γ P) : Derives Δ (P.rename r) :=
    of_eq (by simp only [Formula.raise, rename_comp]; rfl) (under (under proof E) M)
  have within : Derives Δ (RestrictionSyntax.subset (r history) whole) := of_eq
    (RestrictionSyntax.subset_rename history.castSucc (Fin.last m) Fin.castSucc)
    (under (.hyp (Or.inl rfl) : Derives (Context.add E (Context.image Formula.raise Γ)) E) M)
  have merged := of_eq (donorHistoryJoin_rename history left right pack r) (move join)
  obtain ⟨inLeft, inRight⟩ := donor_history_child_subsets (r history) (r left) (r right) (r pack) merged
  have leftAt := donor_history_checked_at entry (r left) whole p
    (of_eq (donorHistoryChecked_rename entry left r) (move leftChecked))
    (donor_history_subset_trans (r left) (r history) whole inLeft within)
  have rightAt := donor_history_checked_at entry (r right) whole p
    (of_eq (donorHistoryChecked_rename entry right r) (move rightChecked))
    (donor_history_subset_trans (r right) (r history) whole inRight within)
  have added : Derives Δ ((Formula.equal p (r pack)).imp (entry.rename (SyntaxAtomSyntax.two whole p))) := by
    apply Derives.impI
    exact donor_row_replace entry whole (r pack) p (eq_symm (.hyp (Or.inl rfl)))
      (add (root r whole (ZFContext.under (ZFContext.under zf E) M) move within) _)
  have origins := Derives.impE (Derives.conjL (donor_history_join_at (r history) (r left) (r right) (r pack) p merged))
    (.hyp (Or.inl rfl))
  exact .impE (disj_imp (disj_imp leftAt rightAt) added) origins

def donorHistoryHas {m : Nat} (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) history.castSucc).conj
    (donorHistoryRecord (Fin.castSucc ∘ node) (Fin.castSucc ∘ code) (Fin.last m)))

theorem donorHistoryHas_rename {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (donorHistoryHas history node code).rename r = donorHistoryHas (r history) (r ∘ node) (r ∘ code) := by
  simp only [donorHistoryHas, Source.Formula.rename, donorHistoryRecord_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def]

private theorem donor_history_has_intro {m : Nat} {Γ : Context m} (history pack : Fin m)
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (member : Derives Γ (.mem pack history)) (row : Derives Γ (donorHistoryRecord node code pack)) :
    Derives Γ (donorHistoryHas history node code) := by
  apply Derives.exI pack
  simpa only [Formula.instantiate, Source.Formula.rename, donorHistoryRecord_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq, Function.comp_def] using (.conjI member row)

private theorem donor_history_has_mono {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history containing : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (member : Derives Γ (donorHistoryHas history node code))
    (inside : Derives Γ (RestrictionSyntax.subset history containing)) :
    Derives Γ (donorHistoryHas containing node code) := by
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r p => (Formula.mem (p 0) (r history)).conj (donorHistoryRecord (r ∘ node) (r ∘ code) (p 0)))
    member (donorHistoryHas containing node code) ?_
  intro l Δ r p _ move row
  have subset := of_eq (RestrictionSyntax.subset_rename history containing r) (move inside)
  have present := Derives.impE (RestrictionSyntax.subset_at (r history) (r containing) (p 0) subset) (.conjL row)
  exact of_eq (donorHistoryHas_rename containing node code r).symm
    (donor_history_has_intro (r containing) (p 0) (r ∘ node) (r ∘ code) present (.conjR row))

private theorem with_checked_donor_history_join {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (entry : Formula 2) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (left right : Fin m)
    (leftChecked : Derives Γ (donorHistoryChecked entry left))
    (rightChecked : Derives Γ (donorHistoryChecked entry right))
    (checkRoot : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (whole pack : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryRecord (r ∘ node) (r ∘ output) pack) →
      Derives Δ (RestrictionSyntax.subset (r left) whole) →
      Derives Δ (RestrictionSyntax.subset (r right) whole) →
      Derives Δ (entry.rename (SyntaxAtomSyntax.two whole pack)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked entry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_donor_history_join zf left right node output out ?_
  intro l Δ r pack history zf₁ move root join present
  have checked := donor_history_check_join zf₁ entry history (r left) (r right) pack join
    (of_eq (donorHistoryChecked_rename entry left r) (move leftChecked))
    (of_eq (donorHistoryChecked_rename entry right r) (move rightChecked)) ?_
  · exact use r history zf₁ move checked (donor_history_has_intro history pack (r ∘ node) (r ∘ output) present root)
  · intro k Ξ s whole zf₂ lift subset
    let u := s ∘ r
    have keep {P : Formula m} (proof : Derives Γ P) : Derives Ξ (P.rename u) :=
      of_eq (rename_comp P r s) (lift (move proof))
    have shifted := of_eq (donorHistoryJoin_rename _ _ _ _ s) (lift join)
    obtain ⟨leftIn, rightIn⟩ := donor_history_child_subsets (s history) (u left) (u right) (s pack) shifted
    exact checkRoot u whole (s pack) zf₂ keep (of_eq (donorHistoryRecord_rename _ _ _ s) (lift root))
      (donor_history_subset_trans (u left) (s history) whole leftIn subset)
      (donor_history_subset_trans (u right) (s history) whole rightIn subset)

/-- Open the checked entry at the exact packed record of a requested program. -/
theorem with_checked_donor_history_record {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (entry : Formula 2) (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (checked : Derives Γ (donorHistoryChecked entry history))
    (known : Derives Γ (donorHistoryHas history node code)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (pack : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryRecord (r ∘ node) (r ∘ code) pack) →
      Derives Δ (entry.rename (SyntaxAtomSyntax.two (r history) pack)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r v => (Formula.mem (v 0) (r history)).conj (donorHistoryRecord (r ∘ node) (r ∘ code) (v 0)))
    known out ?_
  intro l Δ r v zf₁ move item
  have inside : Derives Δ (RestrictionSyntax.subset (r history) (r history)) := .allI (.impI (.hyp (Or.inl rfl)))
  have row := donor_history_checked_at entry (r history) (r history) (v 0)
    (of_eq (donorHistoryChecked_rename entry history r) (move checked)) inside
  exact use r (v 0) zf₁ move (.conjR item) (.impE row (.conjL item))

def binaryDonorChild {m : Nat} (node : Fin 6 → Fin m) (inputs : Fin 4 → Fin m) (j : Fin 2) : Fin 6 → Fin m :=
  bodyTraceSlots (node 0) (node 1) (inputs (j.castAdd 2)) (node 3) (node 4) (inputs (j.natAdd 2))

private theorem binaryDonorChild_comp {m l : Nat} (r : Fin m → Fin l) (node : Fin 6 → Fin m)
    (inputs : Fin 4 → Fin m) (j : Fin 2) :
    r ∘ binaryDonorChild node inputs j = binaryDonorChild (r ∘ node) (r ∘ inputs) j :=
  bodyTraceSlots_comp r _ _ _ _ _ _

private theorem binaryDonorRow_rename (kind : Fin 4) (evidence : Formula 10) {m l : Nat} (node : Fin 6 → Fin m)
    (inputs left right output : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (binaryDonorRow evidence kind node inputs left right output).rename r =
      binaryDonorRow evidence kind (r ∘ node) (r ∘ inputs) (r ∘ left) (r ∘ right) (r ∘ output) := by
  simp only [binaryDonorRow, Source.Formula.rename, bodyDonorAt_rename, bodyTraceSlots_comp,
    ProjectSourceCodeSyntax.sourceCode_rename, ProjectCompilerCodeSyntax.compiled_rename, SyntaxLogicalSyntax.binaryCode_rename,
    rename_comp, codeSlots_comp, prefixSlots_comp, evaluationSlots_comp, Function.comp_def]

private def binaryDonorHistoryRow (kind : Fin 4) {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 12 → Fin m) : Formula m :=
  let inputs : Fin 4 → Fin m := fun j => v (j.castAdd 8)
  let left : Fin 4 → Fin m := fun j => v ((j.castAdd 4).natAdd 4)
  let right : Fin 4 → Fin m := fun j => v ((j.natAdd 4).natAdd 4)
  (localBinaryDonorRow kind node output v).conj
    ((donorHistoryHas history (binaryDonorChild node inputs 0) left).conj
      (donorHistoryHas history (binaryDonorChild node inputs 1) right))

private theorem binaryDonorHistoryRow_rename (kind : Fin 4) {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 12 → Fin m) (r : Fin m → Fin l) :
    (binaryDonorHistoryRow kind history node output v).rename r =
      binaryDonorHistoryRow kind (r history) (r ∘ node) (r ∘ output) (r ∘ v) := by
  simp only [binaryDonorHistoryRow, Source.Formula.rename, localBinaryDonorRow_rename, donorHistoryHas_rename,
    binaryDonorChild_comp] <;> rfl

def donorBinaryHistoryLink (kind : Fin 4) {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) : Formula m :=
  existsMany 12 (binaryDonorHistoryRow kind (old 12 history) (old 12 ∘ node) (old 12 ∘ output) (slot 12))

theorem binary_donor_history_link {m : Nat} {Γ : Context m} (evidence : Formula 10) (kind : Fin 4)
    (history : Fin m) (node : Fin 6 → Fin m) (inputs left right output : Fin 4 → Fin m)
    (binary : Derives Γ (binaryDonorRow evidence kind node inputs left right output))
    (leftPresent : Derives Γ (donorHistoryHas history (binaryDonorChild node inputs 0) left))
    (rightPresent : Derives Γ (donorHistoryHas history (binaryDonorChild node inputs 1) right)) :
    Derives Γ (donorBinaryHistoryLink kind history node output) := by
  let children : Fin 8 → Fin m := Fin.addCases (m := 4) (n := 4) left right
  let fields : Fin 12 → Fin m := Fin.addCases (m := 4) (n := 8) inputs children
  have parent : Derives Γ (binaryDonorRow localDonorChild kind node inputs left right output) :=
    .conjI (.conjL binary) (.conjI (donor_child_at_program evidence _ _ (.conjL (.conjR binary)))
      (.conjI (donor_child_at_program evidence _ _ (.conjL (.conjR (.conjR binary))))
        (.conjR (.conjR (.conjR binary)))))
  have row : Derives Γ (binaryDonorHistoryRow kind history node output fields) := by
    simpa only [binaryDonorHistoryRow, localBinaryDonorRow, fields, children, Fin.addCases_left, Fin.addCases_right] using
      (Derives.conjI parent (Derives.conjI leftPresent rightPresent))
  apply HornBinderRules.intro_many 12 _ fields
  have nodes : assign 12 fields ∘ (old 12 ∘ node) = node := funext (fun j => assign_old 12 fields (node j))
  have codes : assign 12 fields ∘ (old 12 ∘ output) = output := funext (fun j => assign_old 12 fields (output j))
  simpa only [binaryDonorHistoryRow_rename, assign_old, nodes, codes,
    show assign 12 fields ∘ slot 12 = fields from funext (assign_slot 12 fields)] using row

theorem with_binary_donor_history_link {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4)
    (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (linked : Derives Γ (donorBinaryHistoryLink kind history node output)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (inputs left right : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (binaryDonorRow localDonorChild kind (r ∘ node) inputs left right (r ∘ output)) →
      Derives Δ (donorHistoryHas (r history) (binaryDonorChild (r ∘ node) inputs 0) left) →
      Derives Δ (donorHistoryHas (r history) (binaryDonorChild (r ∘ node) inputs 1) right) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 12
    (fun r v => binaryDonorHistoryRow kind (r history) (r ∘ node) (r ∘ output) v) linked out ?_
  intro l Δ r v zf₁ move row
  exact use r (fun j => v (j.castAdd 8)) (fun j => v ((j.castAdd 4).natAdd 4))
    (fun j => v ((j.natAdd 4).natAdd 4)) zf₁ move (.conjL row) (.conjL (.conjR row)) (.conjR (.conjR row))

set_option maxHeartbeats 1500000 in
/-- Merge the checked histories of the actual binary children. The root
validator receives both exact child programs in the same containing history. -/
theorem with_binary_donor_history_join {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (entry : Formula 2) (evidence : Formula 10) (kind : Fin 4) (node : Fin 6 → Fin m)
    (inputs left right output : Fin 4 → Fin m) (Hleft Hright : Fin m)
    (binary : Derives Γ (binaryDonorRow evidence kind node inputs left right output))
    (leftChecked : Derives Γ (donorHistoryChecked entry Hleft))
    (rightChecked : Derives Γ (donorHistoryChecked entry Hright))
    (leftChild : Derives Γ (donorHistoryHas Hleft (binaryDonorChild node inputs 0) left))
    (rightChild : Derives Γ (donorHistoryHas Hright (binaryDonorChild node inputs 1) right))
    (checkRoot : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (whole pack : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryRecord (r ∘ node) (r ∘ output) pack) →
      Derives Δ (donorBinaryHistoryLink kind whole (r ∘ node) (r ∘ output)) →
      Derives Δ (entry.rename (SyntaxAtomSyntax.two whole pack)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked entry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_checked_donor_history_join zf entry node output Hleft Hright leftChecked rightChecked ?_ out use
  intro k Ξ u whole pack zf₂ keep root leftIn rightIn
  move_facts keep with [leftChild => leftAt, rightChild => rightAt]
  have atLeft := donor_history_has_mono zf₂ (u Hleft) whole (u ∘ binaryDonorChild node inputs 0) (u ∘ left) leftAt leftIn
  have atRight := donor_history_has_mono zf₂ (u Hright) whole (u ∘ binaryDonorChild node inputs 1) (u ∘ right) rightAt rightIn
  have linked := binary_donor_history_link evidence kind whole (u ∘ node) (u ∘ inputs)
    (u ∘ left) (u ∘ right) (u ∘ output)
    (of_eq (binaryDonorRow_rename kind evidence node inputs left right output u) (keep binary))
    (of_eq (congrArg (fun child => donorHistoryHas whole child (u ∘ left)) (binaryDonorChild_comp u node inputs 0)) atLeft)
    (of_eq (congrArg (fun child => donorHistoryHas whole child (u ∘ right)) (binaryDonorChild_comp u node inputs 1)) atRight)
  exact checkRoot u whole pack zf₂ keep root linked

private def negationHistoryChild {m : Nat} (node : Fin 6 → Fin m) (v : Fin 7 → Fin m) : Fin 6 → Fin m :=
  bodyTraceSlots (node 0) (node 1) (v 0) (node 3) (node 4) (v 1)

private def bindingHistoryChild {m : Nat} (node : Fin 6 → Fin m) (v : Fin 8 → Fin m) : Fin 6 → Fin m :=
  bodyTraceSlots (node 0) (node 1) (v 0) (v 1) (node 4) (v 2)

private def negationDonorHistoryRow {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (localNegationDonorRow node output v).conj
    (donorHistoryHas history (negationHistoryChild node v) (fun j => v ((j.castAdd 1).natAdd 2)))

private def bindingDonorHistoryRow (universal : Bool) {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 8 → Fin m) : Formula m :=
  (localBindingDonorRow universal node output v).conj
    (donorHistoryHas history (bindingHistoryChild node v) (fun j => v (j.natAdd 4)))

private theorem negationDonorHistoryRow_rename {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (negationDonorHistoryRow history node output v).rename r =
      negationDonorHistoryRow (r history) (r ∘ node) (r ∘ output) (r ∘ v) := by
  have child : r ∘ negationHistoryChild node v = negationHistoryChild (r ∘ node) (r ∘ v) :=
    bodyTraceSlots_comp r _ _ _ _ _ _
  simp only [negationDonorHistoryRow, Source.Formula.rename, localNegationDonorRow_rename, donorHistoryHas_rename, child] <;> rfl

private theorem bindingDonorHistoryRow_rename (universal : Bool) {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (v : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (bindingDonorHistoryRow universal history node output v).rename r =
      bindingDonorHistoryRow universal (r history) (r ∘ node) (r ∘ output) (r ∘ v) := by
  have child : r ∘ bindingHistoryChild node v = bindingHistoryChild (r ∘ node) (r ∘ v) :=
    bodyTraceSlots_comp r _ _ _ _ _ _
  simp only [bindingDonorHistoryRow, Source.Formula.rename, localBindingDonorRow_rename, donorHistoryHas_rename, child] <;> rfl

def donorNegationHistoryLink {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) : Formula m :=
  existsMany 7 (negationDonorHistoryRow (old 7 history) (old 7 ∘ node) (old 7 ∘ output) (slot 7))

def donorBindingHistoryLink (universal : Bool) {m : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) : Formula m :=
  existsMany 8 (bindingDonorHistoryRow universal (old 8 history) (old 8 ∘ node) (old 8 ∘ output) (slot 8))

/-- Open the strict child and its original binder slot from the checked
parent history, keeping the actual input and result programs. -/
theorem with_binding_donor_history_link_exact {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (universal : Bool) (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (hw : Derives Γ (omega (node 0))) (hf : Derives Γ (.mem (node 4) (node 0)))
    (linked : Derives Γ (donorBindingHistoryLink universal history node output)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 8 → Fin l)
      (childNode : Fin 6 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      childNode = bindingHistoryChild (r ∘ node) v →
      Derives Δ (.mem (childNode 2) (r (node 2))) →
      Derives Δ (donorHistoryHas (r history) childNode (fun j => v (j.natAdd 4))) →
      Derives Δ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal)
        (r (node 0)) (childNode 5) (r (node 5))) →
      Derives Δ (.mem (v 3) (r (node 0))) →
      Derives Δ (localBindingDonorRow universal (r ∘ node) (r ∘ output) v) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 8
    (fun r v => bindingDonorHistoryRow universal (r history) (r ∘ node) (r ∘ output) v) linked out ?_
  intro l Δ r v zf₁ move checked
  let childNode := bindingHistoryChild (r ∘ node) v
  have row : Derives Δ (localBindingDonorRow universal (r ∘ node) (r ∘ output) v) := .conjL checked
  have shape := Derives.conjL row
  have layout : Derives Δ (NaturalAdditionSyntax.sum (r (node 0)) (r (node 4)) (r (node 3)) (v 3)) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR shape)))))
  have index := ZFArithmetic.add_range zf₁ (r (node 0)) (r (node 4)) (r (node 3)) (v 3)
    (of_eq (omega_rename _ r) (move hw)) (move hf) layout
  have binder : Derives Δ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal)
      (r (node 0)) (childNode 5) (r (node 5))) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR shape)))))
  exact use r v childNode zf₁ move rfl (.conjL shape) (.conjR checked) binder index row

private theorem history_leaf_rename {n m l : Nat}
    (row : ∀ {k : Nat}, Fin k → (Fin 6 → Fin k) → (Fin 4 → Fin k) → (Fin n → Fin k) → Formula k)
    (mapRow : ∀ {k j : Nat} (H : Fin k) (a : Fin 6 → Fin k) (b : Fin 4 → Fin k) (v : Fin n → Fin k)
      (r : Fin k → Fin j), (row H a b v).rename r = row (r H) (r ∘ a) (r ∘ b) (r ∘ v))
    (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (existsMany n (row (old n history) (old n ∘ node) (old n ∘ output) (slot n))).rename r =
      existsMany n (row (old n (r history)) (old n ∘ (r ∘ node)) (old n ∘ (r ∘ output)) (slot n)) := by
  have nodes : lift n r ∘ (old n ∘ node) = old n ∘ (r ∘ node) := funext (fun j => lift_old n r (node j))
  have codes : lift n r ∘ (old n ∘ output) = old n ∘ (r ∘ output) := funext (fun j => lift_old n r (output j))
  simp only [existsMany_rename, mapRow, lift_old, nodes, codes,
    show lift n r ∘ slot n = slot n from funext (lift_slot n r)]

private theorem history_leaf_intro {n m : Nat} {Γ : Context m}
    (row : ∀ {k : Nat}, Fin k → (Fin 6 → Fin k) → (Fin 4 → Fin k) → (Fin n → Fin k) → Formula k)
    (mapRow : ∀ {k j : Nat} (H : Fin k) (a : Fin 6 → Fin k) (b : Fin 4 → Fin k) (v : Fin n → Fin k)
      (r : Fin k → Fin j), (row H a b v).rename r = row (r H) (r ∘ a) (r ∘ b) (r ∘ v))
    (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (v : Fin n → Fin m)
    (proof : Derives Γ (row history node output v)) :
    Derives Γ (existsMany n (row (old n history) (old n ∘ node) (old n ∘ output) (slot n))) := by
  apply HornBinderRules.intro_many n _ v
  have nodes : assign n v ∘ (old n ∘ node) = node := funext (fun j => assign_old n v (node j))
  have codes : assign n v ∘ (old n ∘ output) = output := funext (fun j => assign_old n v (output j))
  simpa only [mapRow, assign_old, nodes, codes, show assign n v ∘ slot n = v from funext (assign_slot n v)] using proof

private def donorBinaryHistoryAny {m : Nat} (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) : Formula m :=
  (donorBinaryHistoryLink 0 history node output).disj ((donorBinaryHistoryLink 1 history node output).disj
    ((donorBinaryHistoryLink 2 history node output).disj (donorBinaryHistoryLink 3 history node output)))

def donorHistoryLinks {m : Nat} (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) : Formula m :=
  (primitiveDonorEvidence.rename (Fin.addCases node output)).disj
    ((donorNegationHistoryLink history node output).disj ((donorBinaryHistoryAny history node output).disj
      ((donorBindingHistoryLink true history node output).disj (donorBindingHistoryLink false history node output))))

private theorem donorHistoryLinks_rename {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (output : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (donorHistoryLinks history node output).rename r = donorHistoryLinks (r history) (r ∘ node) (r ∘ output) := by
  have slots : (fun j => r (Fin.addCases node output j)) = Fin.addCases (r ∘ node) (r ∘ output) := by
    funext j
    refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
  simp only [donorHistoryLinks, donorBinaryHistoryAny, Source.Formula.rename, rename_comp, slots,
    donorNegationHistoryLink, history_leaf_rename negationDonorHistoryRow negationDonorHistoryRow_rename,
    donorBinaryHistoryLink, history_leaf_rename _ (binaryDonorHistoryRow_rename _),
    donorBindingHistoryLink, history_leaf_rename _ (bindingDonorHistoryRow_rename _)]

private def checkedHistoryPayload {m : Nat} (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)).conj (donorHistoryLinks history node code)

private theorem checkedHistoryPayload_rename {m l : Nat} (history : Fin m) (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (checkedHistoryPayload history node code).rename r = checkedHistoryPayload (r history) (r ∘ node) (r ∘ code) := by
  simp only [checkedHistoryPayload, Source.Formula.rename, ProjectCompilerCodeSyntax.compiled_rename,
    donorHistoryLinks_rename, Function.comp_apply]

private def checkedHistoryRecordAt {m : Nat} (history pack : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) : Formula m :=
  (donorHistoryRecord node code pack).conj (checkedHistoryPayload history node code)

private theorem checkedHistoryRecordAt_rename {m l : Nat} (history pack : Fin m) (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (checkedHistoryRecordAt history pack node code).rename r = checkedHistoryRecordAt (r history) (r pack) (r ∘ node) (r ∘ code) := by
  simp only [checkedHistoryRecordAt, Source.Formula.rename, donorHistoryRecord_rename, checkedHistoryPayload_rename]

/-- Every checked entry identifies its original compiler run and its local
instruction. Each compound arm references exactly its direct child records. -/
def donorCheckedEntry : Formula 2 :=
  existsMany 10 (checkedHistoryRecordAt (old 10 0) (old 10 1)
    (fun j => slot 10 (j.castAdd 4)) (fun j => slot 10 (j.natAdd 6)))

private theorem donorCheckedEntry_at {m : Nat} (history pack : Fin m) :
    donorCheckedEntry.rename (SyntaxAtomSyntax.two history pack) =
      existsMany 10 (checkedHistoryRecordAt (old 10 history) (old 10 pack)
        (fun j => slot 10 (j.castAdd 4)) (fun j => slot 10 (j.natAdd 6))) := by
  have nodes : (fun j : Fin 6 => lift 10 (SyntaxAtomSyntax.two history pack) (slot 10 (j.castAdd 4))) =
      (fun j : Fin 6 => slot 10 (j.castAdd 4)) := funext (fun j => lift_slot 10 _ (j.castAdd 4))
  have codes : (fun j : Fin 4 => lift 10 (SyntaxAtomSyntax.two history pack) (slot 10 (j.natAdd 6))) =
      (fun j : Fin 4 => slot 10 (j.natAdd 6)) := funext (fun j => lift_slot 10 _ (j.natAdd 6))
  simp only [donorCheckedEntry, existsMany_rename, checkedHistoryRecordAt_rename, lift_old, Function.comp_def,
    nodes, codes, show SyntaxAtomSyntax.two history pack 0 = history from rfl,
    show SyntaxAtomSyntax.two history pack 1 = pack from rfl]

private theorem donor_checked_entry_intro {m : Nat} {Γ : Context m} (history pack : Fin m)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (record : Derives Γ (donorHistoryRecord node output pack))
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (links : Derives Γ (donorHistoryLinks history node output)) :
    Derives Γ (donorCheckedEntry.rename (SyntaxAtomSyntax.two history pack)) := by
  let v : Fin 10 → Fin m := Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node output
  have atNode : (fun j : Fin 6 => v (j.castAdd 4)) = node := by
    funext j
    simp only [v, Fin.addCases_left]
  have atCode : (fun j : Fin 4 => v (j.natAdd 6)) = output := by
    funext j
    simp only [v, Fin.addCases_right]
  rw [donorCheckedEntry_at]
  apply HornBinderRules.intro_many 10 _ v
  have row : Derives Γ (checkedHistoryRecordAt history pack node output) := .conjI record (.conjI run links)
  simpa only [checkedHistoryRecordAt_rename, Function.comp_def, assign_old, assign_slot, atNode, atCode] using row

private theorem binary_history_links {m : Nat} {Γ : Context m} (kind : Fin 4) (history : Fin m)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (link : Derives Γ (donorBinaryHistoryLink kind history node output)) :
    Derives Γ (donorHistoryLinks history node output) := by
  have tags : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  have all : Derives Γ (donorBinaryHistoryAny history node output) := by
    rcases tags with rfl | rfl | rfl | rfl
    · exact .disjL link
    · exact .disjR (.disjL link)
    · exact .disjR (.disjR (.disjL link))
    · exact .disjR (.disjR (.disjR link))
  exact .disjR (.disjR (.disjL all))

theorem with_checked_binary_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (evidence : Formula 10) (kind : Fin 4) (node : Fin 6 → Fin m)
    (inputs left right output : Fin 4 → Fin m) (Hleft Hright : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (binary : Derives Γ (binaryDonorRow evidence kind node inputs left right output))
    (leftChecked : Derives Γ (donorHistoryChecked donorCheckedEntry Hleft))
    (rightChecked : Derives Γ (donorHistoryChecked donorCheckedEntry Hright))
    (leftChild : Derives Γ (donorHistoryHas Hleft (binaryDonorChild node inputs 0) left))
    (rightChild : Derives Γ (donorHistoryHas Hright (binaryDonorChild node inputs 1) right))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_binary_donor_history_join zf donorCheckedEntry evidence kind node inputs left right output
    Hleft Hright binary leftChecked rightChecked leftChild rightChild ?_ out use
  intro l Δ r whole pack _ move record links
  exact donor_checked_entry_intro whole pack (r ∘ node) (r ∘ output) record
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move run))
    (binary_history_links kind whole (r ∘ node) (r ∘ output) links)

private theorem empty_donor_history_checked {m : Nat} {Γ : Context m} (z : Fin m) (hz : Derives Γ (empty z)) :
    Derives Γ (donorHistoryChecked donorCheckedEntry z) := by
  apply Derives.allI
  apply Derives.impI
  apply Derives.allI
  apply Derives.impI
  let subset := RestrictionSyntax.subset z.castSucc (Fin.last m)
  let M := Formula.mem (Fin.last (m+1)) z.castSucc.castSucc
  have absent := of_eq (empty_rename _ _)
    (under (of_eq (empty_rename _ _) (under hz subset)) M)
  exact .botE (.impE (empty_at z.castSucc.castSucc (Fin.last (m+1)) absent) (.hyp (Or.inl rfl)))

theorem with_checked_primitive_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (z : Fin m) (hz : Derives Γ (empty z))
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (atom : Derives Γ (primitiveDonorEvidence.rename (Fin.addCases node output))) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have none := empty_donor_history_checked z hz
  refine with_checked_donor_history_join zf donorCheckedEntry node output z z none none ?_ out use
  intro l Δ r whole pack _ move record _ _
  have shape : (fun j => r (Fin.addCases node output j)) = Fin.addCases (r ∘ node) (r ∘ output) := by
    funext j
    refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
  have localAtom : Derives Δ (primitiveDonorEvidence.rename (Fin.addCases (r ∘ node) (r ∘ output))) := by
    simpa only [rename_comp, shape] using move atom
  exact donor_checked_entry_intro whole pack (r ∘ node) (r ∘ output) record
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move run)) (.disjL localAtom)

private theorem with_checked_unary_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node child : Fin 6 → Fin m) (output childCode : Fin 4 → Fin m) (H : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (atChild : Derives Γ (donorHistoryHas H child childCode))
    (links : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (whole : Fin l),
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryHas whole (r ∘ child) (r ∘ childCode)) →
      Derives Δ (donorHistoryLinks whole (r ∘ node) (r ∘ output)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_checked_donor_history_join zf donorCheckedEntry node output H H checked checked ?_ out use
  intro l Δ r whole pack zf₁ move record subset _
  have childAt := donor_history_has_mono zf₁ (r H) whole (r ∘ child) (r ∘ childCode)
    (of_eq (donorHistoryHas_rename H child childCode r) (move atChild)) subset
  exact donor_checked_entry_intro whole pack (r ∘ node) (r ∘ output) record
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move run)) (links r whole move childAt)

theorem with_checked_negation_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (evidence : Formula 10) (node : Fin 6 → Fin m) (source compiled : Fin m) (child output : Fin 4 → Fin m)
    (instruction H : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (negated : Derives Γ (negationDonorRow evidence node source compiled child output instruction))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (atChild : Derives Γ (donorHistoryHas H (bodyTraceSlots (node 0) (node 1) source (node 3) (node 4) compiled) child))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let fields := negationDonorFields source compiled child instruction
  let childNode := negationHistoryChild node fields
  have localRow := local_negation_donor_record evidence node source compiled child output instruction negated
  refine with_checked_unary_donor_history zf node childNode output child H run checked atChild ?_ out use
  intro l Δ r whole move stored
  have row := of_eq (localNegationDonorRow_rename node output fields r) (move localRow)
  have childSlots : r ∘ childNode = negationHistoryChild (r ∘ node) (r ∘ fields) := bodyTraceSlots_comp r _ _ _ _ _ _
  have programs : (fun j => r (fields ((j.castAdd 1).natAdd 2))) = r ∘ child :=
    congrArg (fun code => r ∘ code) (negation_donor_operands source compiled child instruction)
  have links : Derives Δ (negationDonorHistoryRow whole (r ∘ node) (r ∘ output) (r ∘ fields)) := by
    refine .conjI row ?_
    have exactNode := of_eq (congrArg (fun args => donorHistoryHas whole args (r ∘ child)) childSlots) stored
    exact of_eq (congrArg (donorHistoryHas whole (negationHistoryChild (r ∘ node) (r ∘ fields))) programs.symm) exactNode
  exact .disjR (.disjL (history_leaf_intro negationDonorHistoryRow negationDonorHistoryRow_rename
    whole (r ∘ node) (r ∘ output) (r ∘ fields) links))

theorem with_checked_binding_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (evidence : Formula 10) (universal : Bool) (node : Fin 6 → Fin m) (v : Fin 11 → Fin m) (rootIndex H : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (bound : Derives Γ (bindingDonorRow universal evidence node v rootIndex))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (atChild : Derives Γ (donorHistoryHas H (bodyTraceSlots (node 0) (node 1) (v 0) (v 1) (node 4) (v 2))
      (fun j => v ((j.natAdd 4).castAdd 3)))) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (history : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry history) →
      Derives Δ (donorHistoryHas history (r ∘ node) (r ∘ bindingDonorOutput v rootIndex)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let fields : Fin 8 → Fin m := fun j => v (j.castAdd 3)
  let childNode := bindingHistoryChild node fields
  let output := bindingDonorOutput v rootIndex
  let child : Fin 4 → Fin m := fun j => fields (j.natAdd 4)
  have localRow := local_binding_donor_record evidence universal node v rootIndex bound
  refine with_checked_unary_donor_history zf node childNode output child H run checked atChild ?_ out use
  intro l Δ r whole move stored
  have row := of_eq (localBindingDonorRow_rename universal node output fields r) (move localRow)
  have childSlots : r ∘ childNode = bindingHistoryChild (r ∘ node) (r ∘ fields) := bodyTraceSlots_comp r _ _ _ _ _ _
  have links : Derives Δ (bindingDonorHistoryRow universal whole (r ∘ node) (r ∘ output) (r ∘ fields)) :=
    .conjI row (of_eq (congrArg (fun args => donorHistoryHas whole args (r ∘ child)) childSlots) stored)
  have opened := history_leaf_intro (bindingDonorHistoryRow universal) (bindingDonorHistoryRow_rename universal)
    whole (r ∘ node) (r ∘ output) (r ∘ fields) links
  cases universal
  · exact .disjR (.disjR (.disjR (.disjR opened)))
  · exact .disjR (.disjR (.disjR (.disjL opened)))

private def someCheckedDonorHistory {m : Nat} (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) : Formula m :=
  .ex ((donorHistoryChecked donorCheckedEntry (Fin.last m)).conj
    (donorHistoryHas (Fin.last m) (Fin.castSucc ∘ node) (Fin.castSucc ∘ output)))

private theorem someCheckedDonorHistory_rename {m l : Nat} (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (r : Fin m → Fin l) :
    (someCheckedDonorHistory node output).rename r = someCheckedDonorHistory (r ∘ node) (r ∘ output) := by
  simp only [someCheckedDonorHistory, Source.Formula.rename, donorHistoryChecked_rename, donorHistoryHas_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def]

def compiledDonorHistoryEvidence : Formula 10 := someCheckedDonorHistory (Fin.castAdd 4) (Fin.natAdd 6)

theorem compiledDonorHistoryEvidence_at {m : Nat} (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) :
    compiledDonorHistoryEvidence.rename (Fin.addCases node output) = someCheckedDonorHistory node output := by
  have nodes : Fin.addCases node output ∘ Fin.castAdd 4 = node := by
    funext j
    simp only [Function.comp_apply, Fin.addCases_left]
  have codes : Fin.addCases node output ∘ Fin.natAdd 6 = output := by
    funext j
    simp only [Function.comp_apply, Fin.addCases_right]
  simp only [compiledDonorHistoryEvidence, someCheckedDonorHistory_rename, nodes, codes]

theorem with_compiled_donor_history_evidence {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (program : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence node output)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry H) →
      Derives Δ (donorHistoryHas H (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r v => (donorHistoryChecked donorCheckedEntry (v 0)).conj (donorHistoryHas (v 0) (r ∘ node) (r ∘ output)))
    (of_eq (compiledDonorHistoryEvidence_at node output) (.conjR program)) out ?_
  intro l Δ r v zf₁ move row
  exact use r (v 0) zf₁ move (.conjL row) (.conjR row)

private theorem donor_history_evidence_intro {m : Nat} {Γ : Context m} (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (history : Fin m) (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (root : Derives Γ (donorHistoryHas history node output)) :
    Derives Γ (compiledDonorHistoryEvidence.rename (Fin.addCases node output)) := by
  apply of_eq (compiledDonorHistoryEvidence_at node output).symm
  apply Derives.exI history
  simpa only [Formula.instantiate, Source.Formula.rename, donorHistoryChecked_rename, donorHistoryHas_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq, Function.comp_def] using (Derives.conjI checked root)

private theorem with_binary_history_from_row {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4)
    (node : Fin 6 → Fin m) (inputs left right output : Fin 4 → Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (row : Derives Γ (binaryDonorRow compiledDonorHistoryEvidence kind node inputs left right output)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l),
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry H) →
      Derives Δ (donorHistoryHas H (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let a := binaryDonorChild node inputs 0
  let b := binaryDonorChild node inputs 1
  have leftBody : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence a left) := .conjL (.conjR row)
  have rightBody : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence b right) := .conjL (.conjR (.conjR row))
  refine with_compiled_donor_history_evidence zf a left leftBody out ?_
  intro l Δ r L zf₁ move leftChecked leftRoot
  refine NativeProofQuotation.eliminate_objects zf₁ 1
    (fun s v => (donorHistoryChecked donorCheckedEntry (v 0)).conj
      (donorHistoryHas (v 0) (s ∘ (r ∘ b)) (s ∘ (r ∘ right))))
    (of_eq (compiledDonorHistoryEvidence_at (r ∘ b) (r ∘ right))
      (.conjR (of_eq (bodyDonorAt_rename _ b right r) (move rightBody)))) (out.rename r) ?_
  intro k Θ s v zf₂ lift rightHistory
  let u := s ∘ r
  have keep {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P r s) (lift (move proof))
  have leftAt := of_eq (donorHistoryHas_rename L (r ∘ a) (r ∘ left) s) (lift leftRoot)
  have leftLink : Derives Θ (donorHistoryHas (s L) (binaryDonorChild (u ∘ node) (u ∘ inputs) 0) (u ∘ left)) :=
    of_eq (congrArg (fun n => donorHistoryHas (s L) n (u ∘ left)) (binaryDonorChild_comp u node inputs 0)) leftAt
  have rightLink : Derives Θ (donorHistoryHas (v 0) (binaryDonorChild (u ∘ node) (u ∘ inputs) 1) (u ∘ right)) :=
    of_eq (congrArg (fun n => donorHistoryHas (v 0) n (u ∘ right)) (binaryDonorChild_comp u node inputs 1)) (.conjR rightHistory)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_checked_binary_donor_history zf₂ compiledDonorHistoryEvidence kind (u ∘ node) (u ∘ inputs)
    (u ∘ left) (u ∘ right) (u ∘ output) (s L) (v 0)
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep run))
    (of_eq (binaryDonorRow_rename kind _ _ _ _ _ _ u) (keep row))
    (of_eq (donorHistoryChecked_rename _ L s) (lift leftChecked)) (.conjL rightHistory) leftLink rightLink (out.rename u) ?_
  intro p Ω t H _ carry checked present
  exact of_eq (rename_comp out u t).symm
    (use (t ∘ u) H (fun proof => of_eq (rename_comp _ u t) (carry (keep proof))) checked present)

private theorem with_negation_history_from_row {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (source compiled : Fin m) (child output : Fin 4 → Fin m) (instruction : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (row : Derives Γ (negationDonorRow compiledDonorHistoryEvidence node source compiled child output instruction))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l),
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry H) →
      Derives Δ (donorHistoryHas H (r ∘ node) (r ∘ output)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let a := bodyTraceSlots (node 0) (node 1) source (node 3) (node 4) compiled
  have childBody : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence a child) := .conjL (.conjR row)
  refine with_compiled_donor_history_evidence zf a child childBody out ?_
  intro l Δ r H zf₁ move checked root
  have rooted := of_eq (congrArg (fun n => donorHistoryHas H n (r ∘ child))
    (bodyTraceSlots_comp r (node 0) (node 1) source (node 3) (node 4) compiled)) root
  refine with_checked_negation_donor_history zf₁ compiledDonorHistoryEvidence (r ∘ node) (r source) (r compiled)
    (r ∘ child) (r ∘ output) (r instruction) H (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move run))
    (of_eq (negationDonorRow_rename _ _ _ _ _ _ _ r) (move row)) checked rooted (out.rename r) ?_
  intro k Ξ s store _ lift ready present
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) store (fun proof => of_eq (rename_comp _ r s) (lift (move proof))) ready present)

private theorem bindingDonorOutput_comp {m l : Nat} (r : Fin m → Fin l) (v : Fin 11 → Fin m) (h : Fin m) :
    r ∘ bindingDonorOutput v h = bindingDonorOutput (r ∘ v) (r h) := by
  funext j
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => ?_))) j
  have onlyIndex : t = (0 : Fin 1) := Subsingleton.elim _ _
  rw [onlyIndex]
  rfl

private theorem with_binding_history_from_row {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (universal : Bool)
    (node : Fin 6 → Fin m) (v : Fin 11 → Fin m) (h : Fin m)
    (run : Derives Γ (ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)))
    (row : Derives Γ (bindingDonorRow universal compiledDonorHistoryEvidence node v h)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l),
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (donorHistoryChecked donorCheckedEntry H) →
      Derives Δ (donorHistoryHas H (r ∘ node) (r ∘ bindingDonorOutput v h)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let a := bodyTraceSlots (node 0) (node 1) (v 0) (v 1) (node 4) (v 2)
  let child : Fin 4 → Fin m := fun j => v ((j.natAdd 4).castAdd 3)
  have childBody : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence a child) := .conjL (.conjR row)
  refine with_compiled_donor_history_evidence zf a child childBody out ?_
  intro l Δ r H zf₁ move checked root
  have rooted := of_eq (congrArg (fun n => donorHistoryHas H n (r ∘ child))
    (bodyTraceSlots_comp r (node 0) (node 1) (v 0) (v 1) (node 4) (v 2))) root
  refine with_checked_binding_donor_history zf₁ compiledDonorHistoryEvidence universal (r ∘ node) (r ∘ v) (r h) H
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move run))
    (of_eq (bindingDonorRow_rename universal _ _ _ _ r) (move row)) checked rooted (out.rename r) ?_
  intro k Ξ s store _ lift ready present
  have exactOutput := of_eq (congrArg (fun code => donorHistoryHas store (s ∘ (r ∘ node)) (s ∘ code))
    (bindingDonorOutput_comp r v h).symm) present
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) store (fun proof => of_eq (rename_comp _ r s) (lift (move proof))) ready exactOutput)

private theorem finish_history_extension {m l : Nat} {Γ : Context m} {Δ : Context l}
    (node : Fin 6 → Fin m) (len rows : Fin m) (out : Formula m) (r : Fin m → Fin l) (code : Fin 4 → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (typed : Derives Δ (programCode.rename (codeSlots (r (node 0)) (code 0) (code 1) (code 2) (code 3))))
    (retainedRows : Derives Δ (programPrefix.rename (prefixSlots (r len) (r rows) (code 2))))
    (assemble : (∀ {k} {Ξ : Context k} (s : Fin l → Fin k) (H : Fin k),
      (∀ {P}, Derives Δ P → Derives Ξ (P.rename s)) →
      Derives Ξ (donorHistoryChecked donorCheckedEntry H) →
      Derives Ξ (donorHistoryHas H (s ∘ (r ∘ node)) (s ∘ code)) →
      Derives Ξ ((out.rename r).rename s)) → Derives Δ (out.rename r))
    (use : ∀ {k} {Ξ : Context k} (s : Fin m → Fin k) (result : Fin 4 → Fin k),
      (∀ {P}, Derives Γ P → Derives Ξ (P.rename s)) →
      Derives Ξ (programCode.rename (codeSlots (s (node 0)) (result 0) (result 1) (result 2) (result 3))) →
      Derives Ξ (compiledDonorHistoryEvidence.rename (Fin.addCases (s ∘ node) result)) →
      Derives Ξ (programPrefix.rename (prefixSlots (s len) (s rows) (result 2))) →
      Derives Ξ (out.rename s)) : Derives Δ (out.rename r) := by
  apply assemble
  intro k Ξ s H keep checked present
  let u := s ∘ r
  have carry {P : Formula m} (proof : Derives Γ P) := of_eq (rename_comp P r s) (keep (move proof))
  move_facts keep with [typed => program : programCode_at_rename, retainedRows => kept : programPrefix_at_rename]
  exact of_eq (rename_comp out r s).symm
    (use u (s ∘ code) carry program (donor_history_evidence_intro (u ∘ node) (s ∘ code) H checked present) kept)

set_option maxHeartbeats 1250000 in
private theorem history_extension_from_branch {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z n b f root : Fin m)
    (run : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (seed : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (programCode.rename (codeSlots (r w) (seed 0) (seed 1) (seed 2) (seed 3))) →
      ∀ out : Formula l,
      (∀ {p} {Ξ : Context p} (s : Fin l → Fin p) (code : Fin 4 → Fin p),
        (∀ {P}, Derives Δ P → Derives Ξ (P.rename s)) →
        Derives Ξ (programCode.rename (codeSlots (s (r w)) (code 0) (code 1) (code 2) (code 3))) →
        Derives Ξ (compiledDonorHistoryEvidence.rename
          (Fin.addCases (s ∘ bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)) code)) →
        Derives Ξ (programPrefix.rename (prefixSlots (s (seed 1)) (s (seed 2)) (code 2))) →
        Derives Ξ (out.rename s)) → Derives Δ out) :
    Derives Γ ((bodyDonorExtensionTrace compiledDonorHistoryEvidence).rename (bodyTraceSlots w z n b f root)) := by
  let node := bodyTraceSlots w z n b f root
  let seed : Fin 4 → Fin (m+4) := slot 4
  let start := programCode.rename (codeSlots (old 4 w) (seed 0) (seed 1) (seed 2) (seed 3))
  let out := existsMany 4 (donorExtensionAt compiledDonorHistoryEvidence (old 4 ∘ (old 4 ∘ node))
    (old 4 (seed 1)) (old 4 (seed 2)) (slot 4))
  apply of_eq (bodyDonorExtensionTrace_at compiledDonorHistoryEvidence node).symm
  apply OriginalUniversalBlock.intro_many 4
  apply Derives.impI
  change Derives (Context.add start (raisedContext 4 Γ)) out
  have pass {P : Formula m} (proof : Derives Γ P) := HornBinderRules.under_body 4 proof start
  refine run (old 4) seed (HornBinderRules.zf_body 4 hZ start) pass (.hyp (Or.inl rfl)) out ?_
  intro l Δ r result _ typed history kept
  let target := r ∘ (old 4 ∘ node)
  have coordinates : lift 4 r ∘ (old 4 ∘ (old 4 ∘ node)) = old 4 ∘ target :=
    funext (fun j => lift_old 4 r ((old 4 ∘ node) j))
  simp only [out, existsMany_rename, donorExtensionAt_rename, coordinates, lift_old,
    show lift 4 r ∘ slot 4 = slot 4 from funext (lift_slot 4 r)]
  apply HornBinderRules.intro_many 4 _ result
  have nodes : assign 4 result ∘ (old 4 ∘ target) = target := funext (fun j => assign_old 4 result (target j))
  simp only [donorExtensionAt_rename, nodes, assign_old,
    show assign 4 result ∘ slot 4 = result from funext (assign_slot 4 result)]
  have stored := of_eq (congrArg (fun args => compiledDonorHistoryEvidence.rename (Fin.addCases (r ∘ args) result))
    (bodyTraceSlots_comp (old 4) w z n b f root).symm) history
  exact .conjI (.conjI typed stored) kept

open FormulaCodeCaseLogic in
set_option maxHeartbeats 2300000 in
private theorem compiled_history_step {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n b f root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (lower : Derives Γ (bodyTraceBelow (bodyDonorExtensionTrace compiledDonorHistoryEvidence) w z n))
    (parsed : Derives Γ (ProjectSourceCodeRecursiveSyntax.allCases w n b f))
    (actual : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b root)) :
    Derives Γ ((bodyDonorExtensionTrace compiledDonorHistoryEvidence).rename (bodyTraceSlots w z n b f root)) := by
  let out := (bodyDonorExtensionTrace compiledDonorHistoryEvidence).rename (bodyTraceSlots w z n b f root)
  let Case (tag : Nat) (bound : Bool) := ProjectSourceCodeRecursiveSyntax.singleCase tag bound w b f n
  have atom : Derives Γ ((ProjectSourceAtomSyntax.atomic w b f n).imp out) := by
    apply Derives.impI
    let P := ProjectSourceAtomSyntax.atomic w b f n
    refine history_extension_from_branch (ZFContext.add hZ P) w z n b f root ?_
    intro l Δ r seed zf move initial goal use
    let node := bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)
    have run := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move (add actual P))
    have zero := of_eq (empty_rename _ r) (move (add hz P))
    refine with_primitive_donor_extension zf (r w) (r z) (r n) (r b) (r f) (r root)
      (of_eq (omega_rename _ r) (move (add hw P))) zero
      (of_eq (ProjectSourceAtomSyntax.atomic_rename _ _ _ _ r) (move (.hyp (Or.inl rfl) : Derives _ P)))
      run (seed 0) (seed 1) (seed 2) (seed 3) initial goal ?_
    intro k Ξ s code zf₁ keep row prefixProof
    have leaf : Derives Ξ (primitiveDonorEvidence.rename (Fin.addCases (s ∘ node) code)) :=
      of_eq (congrArg (fun a => primitiveDonorEvidence.rename (Fin.addCases a code))
        (bodyTraceSlots_comp s (r w) (r z) (r n) (r b) (r f) (r root)).symm) (.conjR row)
    refine finish_history_extension node (seed 1) (seed 2) goal s code keep (.conjL row) prefixProof ?_ use
    intro finish
    exact with_checked_primitive_donor_history zf₁ (s ∘ node) code (s (r z))
      (of_eq (empty_rename _ s) (keep zero)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (keep run))
      leaf (goal.rename s) (fun t H _ lift checked known => finish t H lift checked known)
  have neg : Derives Γ ((Case 4 false).imp out) := by
    apply Derives.impI
    let P := Case 4 false
    refine history_extension_from_branch (ZFContext.add hZ P) w z n b f root ?_
    intro l Δ r seed zf move initial goal use
    let node := bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)
    have run := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move (add actual P))
    refine with_negation_donor_extension compiledDonorHistoryEvidence zf (r w) (r z) (r n) (r b) (r f) (r root)
      (of_eq (omega_rename _ r) (move (add hw P))) (of_eq (empty_rename _ r) (move (add hz P)))
      (of_eq (bodyTraceBelow_rename _ _ _ _ r) (move (add lower P)))
      (of_eq (ProjectSourceCodeRecursiveSyntax.singleCase_rename 4 false _ _ _ _ r)
        (move (.hyp (Or.inl rfl) : Derives _ P))) run seed initial goal ?_
    intro k Ξ s source childCompiler child code operation zf₁ keep row prefixProof
    refine finish_history_extension node (seed 1) (seed 2) goal s code keep
      (.conjL (.conjR (.conjR row))) prefixProof ?_ use
    exact with_negation_history_from_row zf₁ (s ∘ node) source childCompiler child code operation
      (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (keep run)) row (goal.rename s)
  have binary (kind : Fin 4) : Derives Γ ((ProjectSourceCodeRecursiveSyntax.binaryCase kind w b f n).imp out) := by
    apply Derives.impI
    let P := ProjectSourceCodeRecursiveSyntax.binaryCase kind w b f n
    refine history_extension_from_branch (ZFContext.add hZ P) w z n b f root ?_
    intro l Δ r seed zf move initial goal use
    let node := bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)
    have run := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move (add actual P))
    refine with_binary_donor_extension compiledDonorHistoryEvidence zf kind (r w) (r z) (r n) (r b) (r f) (r root)
      (of_eq (omega_rename _ r) (move (add hw P))) (of_eq (empty_rename _ r) (move (add hz P)))
      (of_eq (bodyTraceBelow_rename _ _ _ _ r) (move (add lower P)))
      (of_eq (ProjectSourceCodeRecursiveSyntax.binaryCase_rename kind _ _ _ _ r)
        (move (.hyp (Or.inl rfl) : Derives _ P))) run seed initial goal ?_
    intro k Ξ s inputs left right code zf₁ keep row prefixProof
    refine finish_history_extension node (seed 1) (seed 2) goal s code keep
      (.conjL (.conjR (.conjR (.conjR row)))) prefixProof ?_ use
    exact with_binary_history_from_row zf₁ kind (s ∘ node) inputs left right code
      (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (keep run)) row (goal.rename s)
  have binding (universal : Bool) : Derives Γ ((Case (if universal then 9 else 10) true).imp out) := by
    apply Derives.impI
    let tag := if universal then 9 else 10
    let P := Case tag true
    refine history_extension_from_branch (ZFContext.add hZ P) w z n b f root ?_
    intro l Δ r seed zf move initial goal use
    let node := bodyTraceSlots (r w) (r z) (r n) (r b) (r f) (r root)
    have run := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move (add actual P))
    refine with_binding_donor_extension universal compiledDonorHistoryEvidence zf (r w) (r z) (r n) (r b) (r f) (r root)
      (of_eq (omega_rename _ r) (move (add hw P))) (of_eq (empty_rename _ r) (move (add hz P)))
      (of_eq (bodyTraceBelow_rename _ _ _ _ r) (move (add lower P)))
      (of_eq (ProjectSourceCodeRecursiveSyntax.singleCase_rename tag true _ _ _ _ r)
        (move (.hyp (Or.inl rfl) : Derives _ P))) run seed initial goal ?_
    intro k Ξ s v h zf₁ keep row _ prefixProof
    refine finish_history_extension node (seed 1) (seed 2) goal s (bindingDonorOutput v h) keep
      (.conjL (.conjR (.conjR row))) prefixProof ?_ use
    exact with_binding_history_from_row zf₁ universal (s ∘ node) v h
      (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (keep run)) row (goal.rename s)
  exact .impE (disj_imp atom (disj_imp neg (disj_imp (binary 0) (disj_imp (binary 1)
    (disj_imp (binary 2) (disj_imp (binary 3) (disj_imp (binding true) (binding false)))))))) parsed

/-- For every internal source code, build a checked history of the actual
compiler and assembled instruction table by strict source-code induction. -/
theorem all_compiled_donor_histories {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (.all (bodyTraceCovered (bodyDonorExtensionTrace compiledDonorHistoryEvidence)
      w.castSucc z.castSucc (Fin.last m))) := by
  refine all_body_traces _ hZ w z hw ?_
  intro l Δ r n b f root zf move lower parsed actual
  exact compiled_history_step zf (r w) (r z) n b f root
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) lower parsed actual

/-- Instantiate the checked history compiler at the actual filter preimage.
The program and its checked history are constructed from the original run. -/
theorem with_compiled_filter_donor_program {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z scope matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (origin : Derives Γ (.ex ((ProjectSourceCodeSyntax.sourceCode w.castSucc (Fin.last m) scope.castSucc z.castSucc).conj
      (ProjectCompilerCodeSyntax.compiled w.castSucc (Fin.last m) scope.castSucc matrix.castSucc))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw : Fin l) (code : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (bodyDonorAt compiledDonorHistoryEvidence
        (bodyTraceSlots (r w) (r z) raw (r scope) (r z) (r matrix)) code) →
      Derives Δ (out.rename r)) :
    Derives Γ out :=
  with_filter_donor_extension hZ compiledDonorHistoryEvidence w z scope matrix hw hz origin
    (all_compiled_donor_histories hZ w z hw hz) out use

private def checkedHistoryPayloadSlots {m : Nat} (history : Fin m)
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) : Fin 11 → Fin m :=
  Fin.lastCases history (Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node code)

private def checkedHistoryPayloadTemplate : Formula 11 :=
  checkedHistoryPayload (Fin.last 10) (Fin.castSucc ∘ Fin.castAdd 4) (Fin.castSucc ∘ Fin.natAdd 6)

private theorem checkedHistoryPayloadTemplate_at {m : Nat} (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) :
    checkedHistoryPayloadTemplate.rename (checkedHistoryPayloadSlots history node code) = checkedHistoryPayload history node code := by
  have nodes : checkedHistoryPayloadSlots history node code ∘ (Fin.castSucc ∘ Fin.castAdd 4) = node := by
    funext j
    simp only [checkedHistoryPayloadSlots, Function.comp_apply, Fin.lastCases_castSucc, Fin.addCases_left]
  have codes : checkedHistoryPayloadSlots history node code ∘ (Fin.castSucc ∘ Fin.natAdd 6) = code := by
    funext j
    simp only [checkedHistoryPayloadSlots, Function.comp_apply, Fin.lastCases_castSucc, Fin.addCases_right]
  simp only [checkedHistoryPayloadTemplate, checkedHistoryPayload_rename, nodes, codes] <;> rfl

private def checkedHistoryTransfer {m : Nat} (payload : Formula 11) (history pack : Fin m)
    (node nextNode : Fin 6 → Fin m) (code nextCode : Fin 4 → Fin m) : Formula m :=
  (donorHistoryRecord node code pack).imp ((donorHistoryRecord nextNode nextCode pack).imp
    ((payload.rename (checkedHistoryPayloadSlots history node code)).imp
      (payload.rename (checkedHistoryPayloadSlots history nextNode nextCode))))

private theorem checked_history_transfer_native {m : Nat} (payload : Formula 11) (history pack : Fin m)
    (node nextNode : Fin 6 → Fin m) (code nextCode : Fin 4 → Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (checkedHistoryTransfer payload history pack node nextNode code nextCode).close) := by
  apply ModelTransfer.derives
  intro M hM
  let e := (Project.FirstOrderSemantics.reduct M).mem
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v fromRecord toRecord carries
  let fromFields : Fin 10 → Fin m := Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node code
  let toFields : Fin 10 → Fin m := Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) nextNode nextCode
  have before := (donor_history_tuple_realizes (M := M) 9 v fromFields pack).mp fromRecord
  have after := (donor_history_tuple_realizes (M := M) 9 v toFields pack).mp toRecord
  have fields := InnerModel.rt_tuple_inj_l before after
  have same : (fun j => v (checkedHistoryPayloadSlots history node code j)) =
      (fun j => v (checkedHistoryPayloadSlots history nextNode nextCode j)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [checkedHistoryPayloadSlots, Fin.lastCases_last]
    · simpa only [checkedHistoryPayloadSlots, Fin.lastCases_castSucc, Function.comp_apply, fromFields, toFields] using congrFun fields k
  apply (DefinableMinimaChoice.realize_rename e payload _ v).mpr
  rw [← same]
  exact (DefinableMinimaChoice.realize_rename e payload _ v).mp carries

/-- Recover the instruction and its links at the exact requested source
and program fields. The two decodings of the packed row coincide. -/
theorem checked_donor_history_at_program {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Derives Γ (donorHistoryHas history node code)) :
    Derives Γ ((ProjectCompilerCodeSyntax.compiled (node 0) (node 2) (node 3) (node 5)).conj (donorHistoryLinks history node code)) := by
  let out := checkedHistoryPayload history node code
  refine with_checked_donor_history_record zf donorCheckedEntry history node code checked known out ?_
  intro l Δ r pack zf₁ _ record row
  refine of_eq (checkedHistoryPayload_rename history node code r).symm ?_
  refine NativeProofQuotation.eliminate_objects zf₁ 10
    (fun s v => checkedHistoryRecordAt (s (r history)) (s pack)
      (fun j => v (j.castAdd 4)) (fun j => v (j.natAdd 6)))
    (of_eq (donorCheckedEntry_at (r history) pack) row) (checkedHistoryPayload (r history) (r ∘ node) (r ∘ code)) ?_
  intro k Ξ s v zf₂ move payload
  let H := s (r history)
  let p := s pack
  let source : Fin 6 → Fin k := fun j => v (j.castAdd 4)
  let program : Fin 4 → Fin k := fun j => v (j.natAdd 6)
  let target := s ∘ (r ∘ node)
  let result := s ∘ (r ∘ code)
  let T := checkedHistoryTransfer checkedHistoryPayloadTemplate H p source target program result
  have law := of_eq (Reverse.source_rename_id T)
    (specialize_native zf₂ (target 0) T id
      (checked_history_transfer_native checkedHistoryPayloadTemplate H p source target program result))
  have verified := Derives.impE (Derives.impE law (.conjL payload))
    (of_eq (donorHistoryRecord_rename _ _ _ s) (move record))
  have fromRow := of_eq (checkedHistoryPayloadTemplate_at H source program).symm (.conjR payload)
  exact of_eq ((checkedHistoryPayloadTemplate_at H target result).trans
    (checkedHistoryPayload_rename _ _ _ s).symm) (Derives.impE verified fromRow)

private theorem history_rejects_record {m k ar headAr headTag : Nat} {Γ : Context m}
    (zf : ZFContext.Evidence Γ) (tag : Nat) (other : tag ≠ headTag) (w root : Fin m)
    (headArgs : Fin headAr → Fin m)
    (hw : Derives Γ (omega w)) (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag w headArgs root))
    (row : ∀ {l}, (Fin m → Fin l) → (Fin k → Fin l) → Formula l)
    (args : ∀ {l}, (Fin k → Fin l) → Fin ar → Fin l)
    (project : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin k → Fin l),
      Derives Δ (row r v) → Derives Δ (SyntaxNodeSyntax.constructor ar tag (r w) (args v) (r root))) :
    Derives Γ (existsMany k (row (old k) (slot k))).neg := by
  apply Derives.impI
  refine NativeProofQuotation.eliminate_objects (ZFContext.add zf _) k row (.hyp (Or.inl rfl)) .bot ?_
  intro l Δ r v zf₁ move record
  exact SyntaxConstructors.disjoint zf₁ ar headAr tag headTag other (r w) (args v) (r ∘ headArgs) (r root)
    (of_eq (omega_rename w r) (move (SourceLogic.add hw _)))
    (project r v record)
    (of_eq (SyntaxNodeSyntax.constructor_rename headAr headTag w headArgs root r) (move (SourceLogic.add head _)))

private theorem history_rejects_constant {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (truth : Bool) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (headArgs : Fin headAr → Fin m)
    (different : SyntaxAtomSyntax.nullaryTag truth ≠ headTag)
    (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ ((constantDonorLeaf truth).rename (Fin.addCases node code)).neg := by
  apply Derives.impI
  let slots : Fin 10 → Fin m :=
    fun i => Fin.addCases (m := 6) (n := 4) (motive := fun _ => Fin m) node code i
  let leaf := (constantDonorLeaf truth).rename slots
  let Δ := Context.add leaf Γ
  have fields : Derives Δ leaf := .hyp (Or.inl rfl)
  have atNode (i : Fin 6) : slots (i.castAdd 4) = node i := by
    simp only [slots, Fin.addCases_left]
  have constant : Derives Δ (SyntaxAtomSyntax.nullary truth (node 0) (node 3) (node 4) (node 2)) := by
    have raw : Derives Δ ((SyntaxAtomSyntax.nullary truth 0 3 4 2).rename slots) := .conjL fields
    simpa only [SyntaxAtomSyntax.nullary_rename, show slots 0 = node 0 from atNode 0, show slots 3 = node 3 from atNode 3,
      show slots 4 = node 4 from atNode 4, show slots 2 = node 2 from atNode 2] using raw
  have same : Derives Δ (.equal (node 2) (node 5)) := by
    have raw : Derives Δ ((Formula.equal 2 5).rename slots) := .conjL (.conjR fields)
    simpa only [Source.Formula.rename, show slots 2 = node 2 from atNode 2, show slots 5 = node 5 from atNode 5] using raw
  let tag := SyntaxAtomSyntax.nullaryTag truth
  have atRoot := HornExprConstructor.output_subst 0 tag (node 0) (node 2) (node 5) Fin.elim0
    same (.conjR constant)
  exact SyntaxConstructors.disjoint (ZFContext.add zf _) 0 headAr tag headTag different
    (node 0) Fin.elim0 headArgs (node 5) (SourceLogic.add hw _) atRoot (SourceLogic.add head _)

private theorem history_rejects_atom {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (equality : Bool) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (headArgs : Fin headAr → Fin m)
    (different : (if equality then 3 else 2) ≠ headTag) (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ ((atomDonorLeaf equality).rename (Fin.addCases node code)).neg := by
  rw [atomDonorLeaf, donor_leaf_at _ (atomDonorRow_rename equality)]
  apply Derives.impI
  refine NativeProofQuotation.eliminate_objects (ZFContext.add zf _) 10
    (fun r v => atomDonorRow equality (r ∘ node) (r ∘ code) v) (.hyp (Or.inl rfl)) .bot ?_
  intro l Δ r v zf₁ move row
  let w := r (node 0)
  let root := r (node 5)
  have omegaAt := of_eq (omega_rename (node 0) r) (move (SourceLogic.add hw _))
  have headAt := of_eq (SyntaxNodeSyntax.constructor_rename headAr headTag (node 0) headArgs (node 5) r)
    (move (SourceLogic.add head _))
  have result := Derives.conjR (.conjL (.conjR row))
  cases equality
  · refine NativeProofQuotation.eliminate_objects zf₁ 1
      (fun s x => (SyntaxAtomSyntax.zeroScalar (s w) (x 0)).conj
        (SyntaxAtomSyntax.memberCode (s w) (x 0) (s (v 1)) (s (v 2)) (s root))) result .bot ?_
    intro k Θ s x zf₂ step member
    exact SyntaxConstructors.disjoint zf₂ 3 headAr 2 headTag different (s w)
      (SyntaxAtomSyntax.three (x 0) (s (v 1)) (s (v 2))) (s ∘ r ∘ headArgs) (s root)
      (of_eq (omega_rename w s) (step omegaAt)) (.conjR member)
      (of_eq (SyntaxNodeSyntax.constructor_rename headAr headTag w (r ∘ headArgs) root s) (step headAt))
  · exact SyntaxConstructors.disjoint zf₁ 2 headAr 3 headTag different w
      (SyntaxAtomSyntax.two (v 1) (v 2)) (r ∘ headArgs) root omegaAt result headAt

private theorem history_rejects_subset {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (headArgs : Fin headAr → Fin m)
    (different : 9 ≠ headTag) (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ (subsetDonorEvidence.rename (Fin.addCases node code)).neg := by
  rw [subsetDonorEvidence, donor_leaf_at _ subsetDonorRow_rename]
  apply Derives.impI
  refine NativeProofQuotation.eliminate_objects (ZFContext.add zf _) 10
    (fun r v => subsetDonorRow (r ∘ node) (r ∘ code) v) (.hyp (Or.inl rfl)) .bot ?_
  intro l Δ r v zf₁ move row
  let w := r (node 0)
  let root := r (node 5)
  have omegaAt := of_eq (omega_rename (node 0) r) (move (SourceLogic.add hw _))
  have headAt := of_eq (SyntaxNodeSyntax.constructor_rename headAr headTag (node 0) headArgs (node 5) r)
    (move (SourceLogic.add head _))
  have suffix := Derives.conjR (.conjR row)
  refine NativeProofQuotation.eliminate_objects zf₁ 8
    (fun s x => ProjectSubsetSyntax.matrix (s w) (s (r (node 3))) (s (r (node 1)))
      (s (v 1)) (s (v 2)) (s (v 9)) x) (.conjL (.conjR suffix)) .bot ?_
  intro k Θ s x zf₂ step expanded
  have outer : Derives Θ (SyntaxLogicalSyntax.singleCode 9 (s w) (x 7) (s (v 9))) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR expanded)))))))
  have atRoot := HornExprConstructor.output_subst 1 9 (s w) (s (v 9)) (s root) (fun _ => x 7)
    (step (.conjL suffix)) outer
  exact SyntaxConstructors.disjoint zf₂ 1 headAr 9 headTag different (s w) (fun _ => x 7)
    (s ∘ r ∘ headArgs) (s root) (of_eq (omega_rename w s) (step omegaAt)) atRoot
    (of_eq (SyntaxNodeSyntax.constructor_rename headAr headTag w (r ∘ headArgs) root s) (step headAt))

private theorem history_no_either {m : Nat} {Γ : Context m} {P Q : Formula m}
    (p : Derives Γ P.neg) (q : Derives Γ Q.neg) : Derives Γ (P.disj Q).neg :=
    .impI (.disjE (.hyp (Or.inl rfl))
      (.impE (SourceLogic.add (SourceLogic.add p _) _) (.hyp (Or.inl rfl)))
      (.impE (SourceLogic.add (SourceLogic.add q _) _) (.hyp (Or.inl rfl))))

private theorem history_choose_right {m : Nat} {Γ : Context m} {P Q : Formula m}
    (h : Derives Γ (P.disj Q)) (bad : Derives Γ P.neg) : Derives Γ Q :=
    .disjE h (.botE (.impE (SourceLogic.add bad _) (.hyp (Or.inl rfl)))) (.hyp (Or.inl rfl))

private theorem history_choose_left {m : Nat} {Γ : Context m} {P Q : Formula m}
    (h : Derives Γ (P.disj Q)) (bad : Derives Γ Q.neg) : Derives Γ P :=
  .disjE h (.hyp (Or.inl rfl)) (.botE (.impE (SourceLogic.add bad _) (.hyp (Or.inl rfl))))

private theorem history_rejects_primitive {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (headArgs : Fin headAr → Fin m)
    (logical : 4 ≤ headTag) (notSubset : 9 ≠ headTag) (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ (primitiveDonorEvidence.rename (Fin.addCases node code)).neg :=
  history_no_either (history_no_either
    (history_rejects_constant zf false node code headArgs (by change 0 ≠ headTag; omega) hw head)
    (history_rejects_constant zf true node code headArgs (by change 1 ≠ headTag; omega) hw head))
    (history_no_either (history_no_either
      (history_rejects_atom zf false node code headArgs (by change 2 ≠ headTag; omega) hw head)
      (history_rejects_atom zf true node code headArgs (by change 3 ≠ headTag; omega) hw head))
      (history_rejects_subset zf node code headArgs notSubset hw head))

private theorem history_rejects_negation {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (headArgs : Fin headAr → Fin m)
    (different : 4 ≠ headTag) (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ (donorNegationHistoryLink history node code).neg :=
  history_rejects_record (ar := 1) zf 4 different (node 0) (node 5) headArgs hw head
    (fun r v => negationDonorHistoryRow (r history) (r ∘ node) (r ∘ code) v) (fun v _ => v 1)
    (fun _ _ row => .conjR (.conjR (.conjR (.conjL (.conjL row)))))

private theorem history_rejects_binding {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (universal : Bool) (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (headArgs : Fin headAr → Fin m) (different : SyntaxLogicalSyntax.quantifierTag universal ≠ headTag)
    (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ (donorBindingHistoryLink universal history node code).neg :=
  history_rejects_record (ar := 1) zf (SyntaxLogicalSyntax.quantifierTag universal) different
    (node 0) (node 5) headArgs hw head
    (fun r v => bindingDonorHistoryRow universal (r history) (r ∘ node) (r ∘ code) v) (fun v _ => v 2)
    (fun _ _ row => .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL (.conjL row))))))))

private theorem history_rejects_binary {m headAr headTag : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (kind : Fin 4) (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (headArgs : Fin headAr → Fin m) (different : SyntaxLogicalSyntax.binaryTag kind ≠ headTag)
    (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxNodeSyntax.constructor headAr headTag (node 0) headArgs (node 5))) :
    Derives Γ (donorBinaryHistoryLink kind history node code).neg :=
  history_rejects_record (ar := 2) zf (SyntaxLogicalSyntax.binaryTag kind) different
    (node 0) (node 5) headArgs hw head
    (fun r v => binaryDonorHistoryRow kind (r history) (r ∘ node) (r ∘ code) v)
    (fun v => SyntaxAtomSyntax.two (v 2) (v 3)) (fun _ _ row =>
      .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL (.conjL row))))))))

set_option maxHeartbeats 1600000 in
/-- Select the checked binary row for the actual compiled connective. -/
theorem binary_donor_history_at_program {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (kind : Fin 4) (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (a b : Fin m)
    (hw : Derives Γ (omega (node 0))) (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind (node 0) a b (node 5)))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Derives Γ (donorHistoryHas history node code)) :
    Derives Γ (donorBinaryHistoryLink kind history node code) := by
  let args := SyntaxAtomSyntax.two a b
  have bound := kind.isLt
  have noPrimitive := history_rejects_primitive (headTag := SyntaxLogicalSyntax.binaryTag kind) zf node code args
    (by change 4 ≤ 5 + kind.val; omega) (by change 9 ≠ 5 + kind.val; omega) hw head
  have noNeg := history_rejects_negation (headTag := SyntaxLogicalSyntax.binaryTag kind) zf history node code args
    (by change 4 ≠ 5 + kind.val; omega) hw head
  have noBind (universal : Bool) := history_rejects_binding (headTag := SyntaxLogicalSyntax.binaryTag kind)
    zf universal history node code args
    (by cases universal <;> simp only [SyntaxLogicalSyntax.quantifierTag, SyntaxLogicalSyntax.binaryTag,
      Bool.false_eq_true, if_false, if_true] <;> omega) hw head
  have noBinary (other : Fin 4) (different : other ≠ kind) :=
    history_rejects_binary (headTag := SyntaxLogicalSyntax.binaryTag kind) zf other history node code args (by
      intro same
      change 5 + other.val = 5 + kind.val at same
      exact different (Fin.ext (by omega))) hw head
  have links := Derives.conjR (checked_donor_history_at_program zf history node code checked known)
  have binary := history_choose_left (history_choose_right (history_choose_right links noPrimitive) noNeg)
    (history_no_either (noBind true) (noBind false))
  rcases binary_kinds kind with rfl | rfl | rfl | rfl
  · exact history_choose_left binary (history_no_either (noBinary 1 (by decide))
      (history_no_either (noBinary 2 (by decide)) (noBinary 3 (by decide))))
  · exact history_choose_left (history_choose_right binary (noBinary 0 (by decide)))
      (history_no_either (noBinary 2 (by decide)) (noBinary 3 (by decide)))
  · exact history_choose_left (history_choose_right (history_choose_right binary (noBinary 0 (by decide)))
      (noBinary 1 (by decide))) (noBinary 3 (by decide))
  · exact history_choose_right (history_choose_right (history_choose_right binary (noBinary 0 (by decide)))
      (noBinary 1 (by decide))) (noBinary 2 (by decide))

/-- Select the negation link in the same checked history using the original
compiled constructor tag. -/
theorem negation_donor_history_at_program {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (body : Fin m)
    (hw : Derives Γ (omega (node 0))) (head : Derives Γ (SyntaxLogicalSyntax.singleCode 4 (node 0) body (node 5)))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Derives Γ (donorHistoryHas history node code)) :
    Derives Γ (donorNegationHistoryLink history node code) := by
  let args : Fin 1 → Fin m := fun _ => body
  have noPrimitive := history_rejects_primitive (headTag := 4) zf node code args (by decide) (by decide) hw head
  have noBinary (kind : Fin 4) := history_rejects_binary (headTag := 4) zf kind history node code args
    (by change 5 + kind.val ≠ 4; omega) hw head
  have noUniversal := history_rejects_binding (headTag := 4) zf true history node code args (by decide) hw head
  have noExistential := history_rejects_binding (headTag := 4) zf false history node code args (by decide) hw head
  have links := Derives.conjR (checked_donor_history_at_program zf history node code checked known)
  have binaries := history_no_either (noBinary 0)
    (history_no_either (noBinary 1) (history_no_either (noBinary 2) (noBinary 3)))
  exact history_choose_left (history_choose_right links noPrimitive)
    (history_no_either binaries (history_no_either noUniversal noExistential))

/-- The actual existential code singles out the binding row in the
checked ambient program history. -/
theorem existential_donor_history_at_program {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (body : Fin m)
    (hw : Derives Γ (omega (node 0))) (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 (node 0) body (node 5)))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Derives Γ (donorHistoryHas history node code)) :
    Derives Γ (donorBindingHistoryLink false history node code) := by
  let args : Fin 1 → Fin m := fun _ => body
  have noPrimitive := history_rejects_primitive (headTag := 10) zf node code args (by decide) (by decide) hw head
  have noNeg := history_rejects_negation (headTag := 10) zf history node code args (by decide) hw head
  have noBinary (kind : Fin 4) := history_rejects_binary (headTag := 10) zf kind history node code args (by
    change 5 + kind.val ≠ 10
    have bound := kind.isLt
    omega) hw head
  have noUniversal := history_rejects_binding (headTag := 10) zf true history node code args (by decide) hw head
  have links := Derives.conjR (checked_donor_history_at_program zf history node code checked known)
  have nonPrimitive := history_choose_right (history_choose_right links noPrimitive) noNeg
  have bindings := history_choose_right nonPrimitive (history_no_either (noBinary 0)
    (history_no_either (noBinary 1) (history_no_either (noBinary 2) (noBinary 3))))
  exact history_choose_right bindings noUniversal

set_option maxHeartbeats 1600000 in
/-- A checked program for a compiled universal can come from a subset
instruction or an ordinary universal instruction. -/
theorem universal_or_subset_donor_history {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m) (body : Fin m)
    (hw : Derives Γ (omega (node 0)))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 9 (node 0) body (node 5)))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Derives Γ (donorHistoryHas history node code)) :
    Derives Γ ((subsetDonorEvidence.rename (Fin.addCases node code)).disj
      (donorBindingHistoryLink true history node code)) := by
  let args : Fin 1 → Fin m := fun _ => body
  have noConstant (b : Bool) :=
    history_rejects_constant (headTag := 9) zf b node code args (by cases b <;> decide) hw head
  have noAtom (b : Bool) :=
    history_rejects_atom (headTag := 9) zf b node code args (by cases b <;> decide) hw head
  have noNeg := history_rejects_negation (headTag := 9) zf history node code args (by decide) hw head
  have noBinary (kind : Fin 4) := history_rejects_binary (headTag := 9) zf kind history node code args (by
    change 5 + kind.val ≠ 9
    have bound := kind.isLt
    omega) hw head
  have noExists := history_rejects_binding (headTag := 9) zf false history node code args (by decide) hw head
  let constants := history_no_either (noConstant false) (noConstant true)
  let atoms := history_no_either (noAtom false) (noAtom true)
  let binaries := history_no_either (noBinary 0) (history_no_either (noBinary 1)
    (history_no_either (noBinary 2) (noBinary 3)))
  have links := Derives.conjR (checked_donor_history_at_program zf history node code checked known)
  refine .disjE links ?_ ?_
  · exact .disjL (history_choose_right (history_choose_right (.hyp (Or.inl rfl))
      (add constants _)) (add atoms _))
  · exact .disjR (history_choose_left (history_choose_right (history_choose_right (.hyp (Or.inl rfl))
      (add noNeg _)) (add binaries _)) (add noExists _))

end BodyInduction

/-- The candidate pair is looked up in the assignment graph. The program
and the set-structure on which it is evaluated are object parameters. -/
private def sat : Project.Formula 1 6 := SetTheory.Internal.satisfies_m (𝒞 := PureKuratowskiProject.convention)
  (.bound 5) (.bound 4) (.bound 3) (.bound 0)

private theorem closed : sat.FreeClosed := by simp -implicitDefEqProofs [sat]

def setTest : Formula 5 :=
  .ex ((Source.SetLanguage.edge 3 4 5).conj (ProjectDecode.reverse sat closed))

def testSlots {V : Type} (w c a g x : V) : Fin 5 → V :=
  Fin.cases w (Fin.cases c (Fin.cases a (Fin.cases g (fun _ => x))))



private abbrev inside {n} (i : Fin n) := Relativization.domain ConstructibleSource.domain i
private abbrev relative {n} (p : Formula n) := Relativization.formula ConstructibleSource.domain p

private def selectedSlots : Fin 5 → Fin 7 :=
  Fin.lastCases 6 (fun i : Fin 4 => ⟨i.val + 1, by omega⟩)

def traceEquation (P : Formula 5) : Formula 6 :=
  .all ((Formula.mem 6 5).iff ((Formula.mem 6 0).conj ((relative P).rename selectedSlots)))

/-- Only values on the candidate product require a truth comparison. The
other conjunct is the universal inclusion already proved from the source equation. -/
def agreesOnProduct (P : Formula 5) : Formula 6 :=
  (Formula.all ((Formula.mem 6 5).imp (.mem 6 0))).conj (.all ((Formula.mem 6 0).imp
    ((Formula.mem 6 5).iff ((relative P).rename selectedSlots))))

/-- The second conjunct recognizes the already opened ambient filtered
name from its equation. Extensionality keeps the original existential witness. -/
def atProduct (P : Formula 5) : Formula 1 :=
  let law := traceEquation P
  let result : Formula 5 := (Formula.ex ((inside 5).conj law)).conj (.all ((agreesOnProduct P).imp (inside 5)))
  let graph : Formula 4 := .all ((inside 4).imp result)
  let code : Formula 3 := .all ((inside 3).imp graph)
  let structureCode : Formula 2 := .all ((inside 2).imp code)
  .all ((inside 1).imp structureCode)

universe u
private abbrev E (M : FirstOrder.Structure.{0,0,0,u} ℒ) := (Project.FirstOrderSemantics.reduct M).mem


private def modelData : Project.Formula 1 3 :=
  let code := SetTheory.Internal.smdl_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 1) (.bound 2) (.bound 0)
  let relation : Project.Formula 1 5 := .iff
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 2))
    (.conj (.mem (.bound 1) (.bound 4)) (.conj (.mem .newest (.bound 4)) (.mem (.bound 1) .newest)))
  .conj code (.forallE (.forallE relation))

private theorem modelData_closed : modelData.FreeClosed := by
  simp -implicitDefEqProofs [modelData, Definitional.Formula.FreeClosed, Project.Formula.orderedPairMem]

def induced := ProjectDecode.reverse modelData modelData_closed

private def binderRule := ProjectDecode.reverse
  (ForcingSeparationBinders.law (𝒞 := PureKuratowskiProject.convention)) ForcingSeparationBinders.law_closed

private def codedStructure : Formula 3 := induced.conj binderRule

/-- U contains the product X. For every candidate its two actual witnesses
of the outer filter lie in U. This bound is independent of the matrix. -/
private def coordinates : Formula 2 :=
  .all (.all (.all (((Formula.mem 2 0).conj (PairSyntax.ordered 2 3 4)).imp
    ((Formula.mem 3 1).conj (.mem 4 1)))))

private def enclosed : Formula 2 :=
  (inside 1).conj ((Formula.mem 0 1).conj (OrdinalSyntax.transitiveSet 1))

/-- The original graph construction remains available inside the layer. -/
private def graphLaw : Formula 2 :=
  ProjectDecode.reverse (ForcingSeparationAssignments.graphLaw (𝒞 := PureKuratowskiProject.convention))
    ForcingSeparationAssignments.graph_law_closed

private def parameterLaw : Formula 2 :=
  ProjectDecode.reverse (ForcingSeparationParameters.law (𝒞 := PureKuratowskiProject.convention))
    ForcingSeparationParameters.law_closed

private def assignmentLaw := graphLaw.conj parameterLaw

/-- The witness set B may be obtained by ordinary Collection in the
ambient model. One transitive layer contains X and every constructible
member of B, even if Collection returned other elements as well. -/
private def boundsCollected : Formula 1 := .all (.ex (
  (enclosed.rename (Fin.cases 0 (fun _ => 2))).conj
    (.all (((Formula.mem 3 1).conj (inside 3)).imp (.mem 3 2)))))

private def ambientTuple := ForcingSeparationTuple.ready.rename (fun _ => (1 : Fin 2))

private def layerRulesFor (structureRule : Formula 3) (assignments : Formula 2) : Formula 1 :=
  let slots : Fin 3 → Fin 4 := fun i => i.succ
  let codes : Formula 2 := .ex ((inside 2).conj (.ex ((inside 3).conj
    ((relative structureRule).rename slots))))
  .all (enclosed.imp (coordinates.conj (codes.conj (ambientTuple.conj (relative assignments)))))

private def layerFormula (structureRule : Formula 3) (assignments : Formula 2) : Formula 1 :=
  boundsCollected.conj (layerRulesFor structureRule assignments)

def layers : Formula 1 := layerFormula codedStructure assignmentLaw

/-- The truth of a recorded root on one already selected assignment. -/
def assignmentRootTruth {m : Nat} (w c a f : Fin m) : Formula m :=
  (ProjectDecode.reverse sat closed).rename (Fin.lastCases f (testSlots w c a f f))

derive_rename assignmentRootTruth {m l : Nat} (w c a f : Fin m) (r : Fin m → Fin l) by
  simp only [assignmentRootTruth, SourceAlgebra.rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
  · simp only [Fin.lastCases_castSucc]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) j <;> rfl

theorem assignment_root_truth_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (w c a f : Fin m) (v : Fin m → M.Carrier .set) :
    Formula.Realize (E M) v (assignmentRootTruth w c a f) ↔
      SetTheory.Internal.Satisfies_d (KuratowskiZF.interpretation hM) (v w) (v c) (v a) (v f) := by
  let slots : Fin 6 → Fin m := Fin.lastCases f (testSlots w c a f f)
  exact (DefinableMinimaChoice.realize_rename (E M) _ slots v).trans
    ((ForcingCodeSelection.decode_realizes hM Fin.rev sat closed (v ∘ slots) (fun _ => v f)).trans
      (SetTheory.Internal.satisfies_sat_l (KuratowskiZF.interpretation hM)
        (ModelTransfer.extensionality hM) _ _ _ _ _))

open PPAC.Migration.Internal OmegaSyntax in
set_option maxHeartbeats 1300000 in
theorem constant_leaf_from_history {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (truth : Bool) (history : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (hw : Source.Derives Γ (omega (node 0)))
    (head : Source.Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth)
      (node 0) Fin.elim0 (node 5)))
    (checked : Source.Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (present : Source.Derives Γ (donorHistoryHas history node output)) :
    Source.Derives Γ ((constantDonorLeaf truth).rename (Fin.addCases node output)) := by
  let args : Fin 0 → Fin m := Fin.elim0
  have tagSmall : SyntaxAtomSyntax.nullaryTag truth ≤ 1 := by cases truth <;> decide
  have notBinary (kind : Fin 4) := history_rejects_binary zf kind history node output args
    (by change 5 + kind.val ≠ SyntaxAtomSyntax.nullaryTag truth; omega) hw head
  have links := Source.Derives.conjR (checked_donor_history_at_program zf history node output checked present)
  have primitives := history_choose_left links (history_no_either
    (history_rejects_negation zf history node output args (by cases truth <;> decide) hw head)
    (history_no_either (history_no_either (notBinary 0)
      (history_no_either (notBinary 1) (history_no_either (notBinary 2) (notBinary 3))))
      (history_no_either
        (history_rejects_binding zf true history node output args (by cases truth <;> decide) hw head)
        (history_rejects_binding zf false history node output args (by cases truth <;> decide) hw head))))
  have constants := history_choose_left primitives (history_no_either
    (history_no_either
      (history_rejects_atom zf false node output args (by cases truth <;> decide) hw head)
      (history_rejects_atom zf true node output args (by cases truth <;> decide) hw head))
    (history_rejects_subset zf node output args (by cases truth <;> decide) hw head))
  cases truth
  · exact history_choose_left constants (history_rejects_constant zf true node output args (by decide) hw head)
  · exact history_choose_right constants (history_rejects_constant zf false node output args (by decide) hw head)

private theorem constant_result_on_assignment {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat} (v : Fin m → M.Carrier .set)
    (truth : Bool) (w U R c f a : Fin m)
    (assigned : Formula.Realize (E M) v (existsEvaluationInputAt w U R c f))
    (evaluation : Formula.Realize (E M) v ((constantEvaluation truth).rename (constantSlots w a))) :
    Formula.Realize (E M) v (assignmentRootTruth w c a f) ↔ if truth then True else False := by
  obtain ⟨model, graph⟩ := (exists_evaluation_input_at_realizes hM w U R c f v).mp assigned
  have atValues := (DefinableMinimaChoice.realize_rename (E M) _ (constantSlots w a) v).mp evaluation
  rw [constantSlots_comp] at atValues
  exact (assignment_root_truth_realizes hM w c a f v).trans
    ((constant_evaluation_realizes hM truth (v w) (v a)).mp atValues (v U) (v R) (v c) (v f) model graph)

open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax OmegaSyntax in
set_option maxHeartbeats 1600000 in
/-- Replay falsum at the actual compiled root in the selected history. -/
theorem falsum_evaluation_from_history {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (history U R c f : Fin m) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (hw : Source.Derives Γ (omega (node 0)))
    (head : Source.Derives Γ (SyntaxNodeSyntax.constructor 0 0 (node 0) Fin.elim0 (node 5)))
    (checked : Source.Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (present : Source.Derives Γ (donorHistoryHas history node output))
    (assigned : Source.Derives Γ (existsEvaluationInputAt (node 0) U R c f)) :
    Source.Derives Γ ((assignmentRootTruth (node 0) c (output 0) f).iff .bot) := by
  let w := node 0
  let a := output 0
  have leaf := constant_leaf_from_history zf false history node output hw head checked present
  have evaluate : Source.Derives Γ ((constantEvaluation false).rename (constantSlots w a)) := by
    simp only [constantDonorLeaf, Source.Formula.rename, rename_comp, constantSlots_comp] at leaf
    exact .conjR (.conjR leaf)
  let law := (existsEvaluationInputAt w U R c f).imp (((constantEvaluation false).rename (constantSlots w a)).imp
    ((assignmentRootTruth w c a f).iff .bot))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (E M) _).mpr
    intro v hAssignment hEval
    have falsum := constant_result_on_assignment hM v false w U R c f a hAssignment hEval
    exact ⟨falsum.mp, falsum.mpr⟩
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native zf w law id cert)
  exact .impE (.impE proof assigned) evaluate

/-- The source connective carried by a recorded binary instruction. -/
def assignmentBinary {m : Nat} (kind : Fin 4) (p q : Formula m) : Formula m :=
  match kind.val with
  | 0 => p.conj q
  | 1 => p.disj q
  | 2 => p.imp q
  | _ => p.iff q

theorem assignment_binary_realizes {V : Type} {m : Nat} (e : V → V → Prop)
    (v : Fin m → V) (kind : Fin 4) (p q : Formula m) :
    Formula.Realize e v (assignmentBinary kind p q) ↔
      binaryTruth kind (Formula.Realize e v p) (Formula.Realize e v q) := by
  rcases binary_kinds kind with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax in
/-- Combine the child comparisons under the same assignment, using the
operation at the recorded parent root. -/
theorem binary_evaluation_at_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w U R c f x y parent : Fin m) (P Q : Formula m)
    (assignment : Source.Derives Γ (existsEvaluationInputAt w U R c f))
    (evaluation : Source.Derives Γ ((binaryEvaluation kind).rename (evaluationSlots w x y parent)))
    (left : Source.Derives Γ ((assignmentRootTruth w c x f).iff P))
    (right : Source.Derives Γ ((assignmentRootTruth w c y f).iff Q)) :
    Source.Derives Γ ((assignmentRootTruth w c parent f).iff (assignmentBinary kind P Q)) := by
  let law := (existsEvaluationInputAt w U R c f).imp
    (((binaryEvaluation kind).rename (evaluationSlots w x y parent)).imp
      (((assignmentRootTruth w c x f).iff P).imp (((assignmentRootTruth w c y f).iff Q).imp
        ((assignmentRootTruth w c parent f).iff (assignmentBinary kind P Q)))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (E M) _).mpr
    intro v hAssignment hEval hLeft hRight
    rw [DefinableMinimaChoice.realize_rename, evaluationSlots_comp] at hEval
    obtain ⟨model, assigned⟩ := (exists_evaluation_input_at_realizes hM w U R c f v).mp hAssignment
    have atRoot := (binary_evaluation_realizes hM kind (v w) (v x) (v y) (v parent)).mp
      hEval (v U) (v R) (v c) (v f) model assigned
    have leftTruth := (assignment_root_truth_realizes hM w c x f v).symm.trans
      (show Formula.Realize (E M) v (assignmentRootTruth w c x f) ↔ Formula.Realize (E M) v P from
        ⟨hLeft.1, hLeft.2⟩)
    have rightTruth := (assignment_root_truth_realizes hM w c y f v).symm.trans
      (show Formula.Realize (E M) v (assignmentRootTruth w c y f) ↔ Formula.Realize (E M) v Q from
        ⟨hRight.1, hRight.2⟩)
    have both := (assignment_root_truth_realizes hM w c parent f v).trans
      (atRoot.trans ((binary_truth_congr kind leftTruth rightTruth).trans
        (assignment_binary_realizes (E M) v kind P Q).symm))
    exact ⟨both.mp, both.mpr⟩
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE (.impE (.impE (.impE proof assignment) evaluation) left) right

open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax in
theorem negation_evaluation_at_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w U R c f child parent : Fin m) (P : Formula m)
    (assignment : Source.Derives Γ (existsEvaluationInputAt w U R c f))
    (evaluation : Source.Derives Γ (norEvaluation.rename (evaluationSlots w child child parent)))
    (body : Source.Derives Γ ((assignmentRootTruth w c child f).iff P)) :
    Source.Derives Γ ((assignmentRootTruth w c parent f).iff P.neg) := by
  let law := (existsEvaluationInputAt w U R c f).imp
    ((norEvaluation.rename (evaluationSlots w child child parent)).imp
      (((assignmentRootTruth w c child f).iff P).imp ((assignmentRootTruth w c parent f).iff P.neg)))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (E M) _).mpr
    intro v hAssignment hEval hBody
    rw [DefinableMinimaChoice.realize_rename, evaluationSlots_comp] at hEval
    obtain ⟨model, assigned⟩ := (exists_evaluation_input_at_realizes hM w U R c f v).mp hAssignment
    have atRoot := (nor_evaluation_realizes hM (v w) (v child) (v child) (v parent)).mp
      hEval (v U) (v R) (v c) (v f) model assigned
    have childTruth := (assignment_root_truth_realizes hM w c child f v).symm.trans
      (show Formula.Realize (E M) v (assignmentRootTruth w c child f) ↔ Formula.Realize (E M) v P from
        ⟨hBody.1, hBody.2⟩)
    let hit := SetTheory.Internal.Satisfies_d (KuratowskiZF.interpretation hM) (v w) (v c) (v child) (v f)
    have either : (hit ∨ hit) ↔ Formula.Realize (E M) v P :=
      ⟨fun h => h.elim childTruth.mp childTruth.mp, fun h => Or.inl (childTruth.mpr h)⟩
    have both := (assignment_root_truth_realizes hM w c parent f v).trans
      (atRoot.trans (not_congr either))
    exact ⟨both.mp, both.mpr⟩
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE (.impE (.impE proof assignment) evaluation) body

private def assignmentUpdateRaw : Project.Formula 1 4 :=
  SetTheory.Internal.senv_update_m (𝒞 := PureKuratowskiProject.convention) (.bound 3) (.bound 2) (.bound 1) .newest

private theorem assignment_update_closed : assignmentUpdateRaw.FreeClosed := by
  simp -implicitDefEqProofs [assignmentUpdateRaw]

def assignmentUpdate : Formula 4 := ProjectDecode.reverse assignmentUpdateRaw assignment_update_closed

theorem assignment_update_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 4 → M.Carrier .set) :
    Formula.Realize (E M) v assignmentUpdate ↔
      SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v 0) (v 1) (v 2) (v 3) := by
  refine (ForcingCodeSelection.decode_realizes hM Fin.rev _ assignment_update_closed v (fun _ => v 0)).trans ?_
  simp only [assignmentUpdateRaw, SetTheory.Internal.senv_update_sat_l (KuratowskiZF.interpretation hM)
    (ModelTransfer.extensionality hM), Project.Term.eval_bound] <;> rfl

private def assignmentBinderUpdate {m : Nat} (f i : Fin m) : Formula (m+2) :=
  assignmentUpdate.rename (existsEvalSlots f.castSucc.castSucc i.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1)))

private def assignmentBinderMember {m : Nat} (U : Fin m) : Formula (m+2) :=
  .mem (Fin.last m).castSucc U.castSucc.castSucc

def assignmentBinderBody {m : Nat} (w c child U f i : Fin m) (P : Formula (m+2)) : Formula m :=
  let lift2 (j : Fin m) := j.castSucc.castSucc
  let run := assignmentRootTruth (lift2 w) (lift2 c) (lift2 child) (Fin.last (m+1))
  .all (.all ((assignmentBinderMember U).imp ((assignmentBinderUpdate f i).imp (run.iff P))))

def assignmentQuantified {m : Nat} (universal : Bool) (U f i : Fin m) (P : Formula (m+2)) : Formula m :=
  let member := assignmentBinderMember U
  let update := assignmentBinderUpdate f i
  if universal then .all (.all (member.imp (update.imp P))) else .ex (.ex (member.conj (update.conj P)))

private theorem assignment_binder_update_realizes
    {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin m → M.Carrier .set) (f i : Fin m) (x g : M.Carrier .set) :
    Formula.Realize (E M) (Fin.lastCases g (Fin.lastCases x v)) (assignmentBinderUpdate f i) ↔
      SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v f) (v i) x g := by
  let env : Fin (m+2) → M.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let slots := existsEvalSlots f.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
  refine (DefinableMinimaChoice.realize_rename (E M) assignmentUpdate slots env).trans ?_
  have layout : (fun j => env (slots j)) = existsEvalSlots (v f) (v i) x g := by
    change (fun j => env (existsEvalSlots f.castSucc.castSucc i.castSucc.castSucc
      (Fin.last m).castSucc (Fin.last (m+1)) j)) = _
    rw [existsEvalSlots_comp]
    simp only [env, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [layout]
  exact assignment_update_realizes hM (existsEvalSlots (v f) (v i) x g)

theorem assignment_exists_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin m → M.Carrier .set) (U f i : Fin m) (P : Formula (m+2)) :
    Formula.Realize (E M) v (assignmentQuantified false U f i P) ↔
      ∃ x g, E M x (v U) ∧ SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v f) (v i) x g ∧
        Formula.Realize (E M) (Fin.lastCases g (Fin.lastCases x v)) P := by
  refine exists_congr (fun x => exists_congr (fun g => and_congr ?_ (and_congr (assignment_binder_update_realizes hM v f i x g) Iff.rfl)))
  simp only [assignmentBinderMember,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last]

open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax in
/-- Replay the original binding instruction using the same value and
the same assignment update in both the original and the compared body. -/
theorem binding_evaluation_at_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (universal : Bool) (w U R c f i child parent : Fin m) (P : Formula (m+2))
    (assignment : Source.Derives Γ (existsEvaluationInputAt w U R c f))
    (evaluation : Source.Derives Γ ((bindingEvaluation universal).rename (existsEvalSlots w child i parent)))
    (body : Source.Derives Γ (assignmentBinderBody w c child U f i P)) :
    Source.Derives Γ ((assignmentRootTruth w c parent f).iff (assignmentQuantified universal U f i P)) := by
  let law := (existsEvaluationInputAt w U R c f).imp
    (((bindingEvaluation universal).rename (existsEvalSlots w child i parent)).imp
      ((assignmentBinderBody w c child U f i P).imp
        ((assignmentRootTruth w c parent f).iff (assignmentQuantified universal U f i P))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (E M) _).mpr
    intro v hAssignment hEval hBody
    rw [DefinableMinimaChoice.realize_rename, existsEvalSlots_comp] at hEval
    obtain ⟨model, assigned⟩ := (exists_evaluation_input_at_realizes hM w U R c f v).mp hAssignment
    let env (x g : M.Carrier .set) : Fin (m+2) → M.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
    have memberAt (x g : M.Carrier .set) :
        Formula.Realize (E M) (env x g) (assignmentBinderMember U) ↔ E M x (v U) := by
      change E M (env x g (Fin.last m).castSucc) (env x g U.castSucc.castSucc) ↔ _
      simp only [env, Fin.lastCases_castSucc, Fin.lastCases_last]
    have updateAt (x g : M.Carrier .set) :
        Formula.Realize (E M) (env x g) (assignmentBinderUpdate f i) ↔
          SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v f) (v i) x g := by
      exact assignment_binder_update_realizes hM v f i x g
    have comparisons (x g : M.Carrier .set) (member : E M x (v U))
        (update : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v f) (v i) x g) :
        SetTheory.Internal.Satisfies_d (KuratowskiZF.interpretation hM) (v w) (v c) (v child) g ↔
          Formula.Realize (E M) (env x g) P := by
      have run := assignment_root_truth_realizes hM w.castSucc.castSucc c.castSucc.castSucc
        child.castSucc.castSucc (Fin.last (m+1)) (env x g)
      have steps := hBody x g ((memberAt x g).mpr member) ((updateAt x g).mpr update)
      simpa only [env, Fin.lastCases_castSucc, Fin.lastCases_last] using run.symm.trans ⟨steps.1, steps.2⟩
    have root := assignment_root_truth_realizes hM w c parent f v
    cases universal
    · have atRoot := (exists_evaluation_realizes hM (v w) (v child) (v i) (v parent)).mp
        hEval (v U) (v R) (v c) (v f) model assigned
      constructor
      · intro hit
        obtain ⟨x, g, member, update, holds⟩ := atRoot.mp (root.mp hit)
        exact ⟨x, g, (memberAt x g).mpr member, (updateAt x g).mpr update,
          (comparisons x g member update).mp holds⟩
      · rintro ⟨x, g, member, update, holds⟩
        have belongs := (memberAt x g).mp member
        have actual := (updateAt x g).mp update
        exact root.mpr (atRoot.mpr ⟨x, g, belongs, actual, (comparisons x g belongs actual).mpr holds⟩)
    · have atRoot := (forall_evaluation_realizes hM (v w) (v child) (v i) (v parent)).mp
        hEval (v U) (v R) (v c) (v f) model assigned
      constructor
      · intro hit x g member update
        have belongs := (memberAt x g).mp member
        have actual := (updateAt x g).mp update
        exact (comparisons x g belongs actual).mp (atRoot.mp (root.mp hit) x g belongs actual)
      · intro holds
        apply root.mpr (atRoot.mpr ?_)
        intro x g member update
        exact (comparisons x g member update).mpr
          (holds x g ((memberAt x g).mpr member) ((updateAt x g).mpr update))
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native hZ w law id cert)
  exact .impE (.impE (.impE proof assignment) evaluation) body


open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax in
private theorem checked_atom_leaf_from_head {m headAr : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (equality : Bool) (history : Fin m) (node : Fin 6 → Fin m)
    (code : Fin 4 → Fin m) (args : Fin headAr → Fin m) (hw : Source.Derives Γ (OmegaSyntax.omega (node 0)))
    (head : Source.Derives Γ (SyntaxNodeSyntax.constructor headAr (if equality then 3 else 2) (node 0) args (node 5)))
    (checked : Source.Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Source.Derives Γ (donorHistoryHas history node code)) :
    Source.Derives Γ ((atomDonorLeaf equality).rename (Fin.addCases node code)) := by
  have noBinary (kind : Fin 4) := history_rejects_binary (headTag := if equality then 3 else 2) zf kind history
    node code args (by
      cases equality
      · change 5 + kind.val ≠ 2
        omega
      · change 5 + kind.val ≠ 3
        omega) hw head
  have noBinding (universal : Bool) := history_rejects_binding (headTag := if equality then 3 else 2) zf universal
    history node code args (by cases equality <;> cases universal <;> decide) hw head
  have links := Source.Derives.conjR (checked_donor_history_at_program zf history node code checked known)
  have primitives := history_choose_left links (history_no_either
    (history_rejects_negation zf history node code args (by cases equality <;> decide) hw head)
    (history_no_either (history_no_either (noBinary 0) (history_no_either (noBinary 1)
      (history_no_either (noBinary 2) (noBinary 3)))) (history_no_either (noBinding true) (noBinding false))))
  have atoms := history_choose_left (history_choose_right primitives (history_no_either
    (history_rejects_constant zf false node code args (by cases equality <;> decide) hw head)
    (history_rejects_constant zf true node code args (by cases equality <;> decide) hw head)))
    (history_rejects_subset zf node code args (by cases equality <;> decide) hw head)
  cases equality
  · exact history_choose_left atoms (history_rejects_atom zf true node code args (by decide) hw head)
  · exact history_choose_right atoms (history_rejects_atom zf false node code args (by decide) hw head)

open PPAC.Migration.Internal SourceAlgebra SyntaxRenameQuerySyntax HornBinderSyntax in
/-- Retain the operand provenance and instruction together in the original
checked row so it can be evaluated in any coded membership structure. -/
theorem checked_atom_row {m headAr : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (equality : Bool) (history : Fin m) (node : Fin 6 → Fin m) (code : Fin 4 → Fin m)
    (args : Fin headAr → Fin m) (hw : Source.Derives Γ (OmegaSyntax.omega (node 0)))
    (head : Source.Derives Γ (SyntaxNodeSyntax.constructor headAr (if equality then 3 else 2) (node 0) args (node 5)))
    (checked : Source.Derives Γ (donorHistoryChecked donorCheckedEntry history))
    (known : Source.Derives Γ (donorHistoryHas history node code)) :
    Source.Derives Γ (existsMany 10 (atomDonorRow equality (old 10 ∘ node) (old 10 ∘ code) (slot 10))) :=
  of_eq (donor_leaf_at (atomDonorRow equality) (atomDonorRow_rename equality) node code)
    (checked_atom_leaf_from_head zf equality history node code args hw head checked known)

section LWitnessHistory
open PPAC.Migration.Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

structure HistoryProgram {m : Nat} (Γ : Context m) (history w z depth free : Fin m) where
  source : Fin m
  compiled : Fin m
  output : Fin 4 → Fin m
  present : Derives Γ (donorHistoryHas history (bodyTraceSlots w z source depth free compiled) output)
  typed : Derives Γ (programCode.rename (codeSlots w (output 0) (output 1) (output 2) (output 3)))

def HistoryProgram.node {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    (p : HistoryProgram Γ history w z depth free) : Fin 6 → Fin m :=
  bodyTraceSlots w z p.source depth free p.compiled

def HistoryProgram.map {m l : Nat} {Γ : Context m} {Δ : Context l}
    {history w z depth free : Fin m} (p : HistoryProgram Γ history w z depth free)
    (r : Fin m → Fin l) (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    HistoryProgram Δ (r history) (r w) (r z) (r depth) (r free) where
  source := r p.source
  compiled := r p.compiled
  output := r ∘ p.output
  present := of_eq (by simp only [donorHistoryHas_rename, Function.comp_def, bodyTraceSlots_comp]) (move p.present)
  typed := of_eq (programCode_at_rename _ _ _ _ _ r) (move p.typed)

structure HistoryBinder {m : Nat} (Γ : Context m) (history w z depth free : Fin m)
    (parent : HistoryProgram Γ history w z depth free) where
  fields : Fin 8 → Fin m
  row : Derives Γ (localBindingDonorRow false parent.node parent.output fields)
  index : Derives Γ (.mem (fields 3) w)
  present : Derives Γ (donorHistoryHas history (bodyTraceSlots w z (fields 0) (fields 1) free (fields 2))
    (fun j => fields (j.natAdd 4)))

def HistoryBinder.child {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    {parent : HistoryProgram Γ history w z depth free}
    (binder : HistoryBinder Γ history w z depth free parent) :
    HistoryProgram Γ history w z (binder.fields 1) free where
  source := binder.fields 0
  compiled := binder.fields 2
  output := fun j => binder.fields (j.natAdd 4)
  present := binder.present
  typed := .conjL (.conjL (.conjR binder.row))

theorem HistoryBinder.depth_step {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    {parent : HistoryProgram Γ history w z depth free} (binder : HistoryBinder Γ history w z depth free parent) :
    Derives Γ (successor (binder.fields 1) depth) :=
  .conjL (.conjR (.conjR (.conjL binder.row)))

theorem HistoryBinder.layout {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    {parent : HistoryProgram Γ history w z depth free} (binder : HistoryBinder Γ history w z depth free parent) :
    Derives Γ (NaturalAdditionSyntax.sum w free depth (binder.fields 3)) :=
  .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL binder.row))))))

theorem HistoryProgram.with_exists {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    (parent : HistoryProgram Γ history w z depth free) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (.mem free w))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history)) (actual body : Fin m)
    (same : Derives Γ (.equal actual parent.compiled))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body actual)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      ∀ move : (∀ {P}, Derives Γ P → Derives Δ (P.rename r)),
      ∀ binder : HistoryBinder Δ (r history) (r w) (r z) (r depth) (r free) (parent.map r move),
      Derives Δ (.equal (r body) binder.child.compiled) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have actualHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body parent.compiled) :=
    HornExprConstructor.output_subst 1 10 w actual parent.compiled (fun _ => body) same head
  have linked := existential_donor_history_at_program zf history parent.node parent.output body hw
    actualHead checked parent.present
  refine with_binding_donor_history_link_exact zf false history parent.node parent.output hw hf linked out ?_
  intro l Δ r v child zf₁ move childAt _ present observed idx row
  subst child
  let binder : HistoryBinder Δ (r history) (r w) (r z) (r depth) (r free) (parent.map r move) := {
    fields := v
    row := of_eq (by simp only [HistoryProgram.node, Function.comp_def, bodyTraceSlots_comp, HistoryProgram.map]) row
    index := idx
    present := present
  }
  have atChild := SyntaxLogicalFields.single_fields zf₁ 10 (r w) (r body) (v 2) (r parent.compiled)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move actualHead)) observed
  exact use r zf₁ move binder atChild


structure HistoryBinary {m : Nat} (Γ : Context m) (history w z depth free : Fin m)
    (parent : HistoryProgram Γ history w z depth free) (kind : Fin 4) where
  left : HistoryProgram Γ history w z depth free
  right : HistoryProgram Γ history w z depth free
  right_lt : Derives Γ (.mem right.source parent.source)
  evaluation : Derives Γ ((binaryEvaluation kind).rename (evaluationSlots w (left.output 0) (right.output 0) (parent.output 0)))

abbrev HistoryConjunction {m : Nat} (Γ : Context m) (history w z depth free : Fin m)
    (parent : HistoryProgram Γ history w z depth free) :=
  HistoryBinary Γ history w z depth free parent 0

theorem HistoryProgram.with_binary_source {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    (parent : HistoryProgram Γ history w z depth free) (kind : Fin 4) (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history)) (actual a b : Fin m)
    (same : Derives Γ (.equal actual parent.compiled))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w a b actual)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      ∀ move : (∀ {P}, Derives Γ P → Derives Δ (P.rename r)),
      ∀ pair : HistoryBinary Δ (r history) (r w) (r z) (r depth) (r free) (parent.map r move) kind,
      Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) pair.left.source pair.right.source (r parent.source)) →
      Derives Δ (.equal (r a) pair.left.compiled) → Derives Δ (.equal (r b) pair.right.compiled) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have actualHead : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w a b parent.compiled) :=
    HornExprConstructor.output_subst 2 (SyntaxLogicalSyntax.binaryTag kind) w actual parent.compiled
      (SyntaxAtomSyntax.two a b) same head
  have linked := binary_donor_history_at_program zf kind history parent.node parent.output a b hw
    actualHead checked parent.present
  refine with_binary_donor_history_link zf kind history parent.node parent.output linked out ?_
  intro l Δ r fields left right zf₁ move row leftSeen rightSeen
  have original := Derives.conjL row
  have observed : Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) (fields 2) (fields 3) (r parent.compiled)) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR original)))))
  have aligned := SyntaxLogicalFields.binary_fields zf₁ kind (r w) (r a) (r b) (fields 2) (fields 3)
    (r parent.compiled) (of_eq (omega_rename _ r) (move hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move actualHead)) observed
  exact use r zf₁ move {
    left := ⟨fields 0, fields 2, left, leftSeen, .conjL (.conjL (.conjR row))⟩
    right := ⟨fields 1, fields 3, right, rightSeen, .conjL (.conjL (.conjR (.conjR row)))⟩
    right_lt := .conjL (.conjR original)
    evaluation := .conjR (.conjR (.conjR (.conjR (.conjR (.conjR row)))))
  } (.conjR (.conjL (.conjR (.conjR original)))) (.conjL aligned) (.conjR aligned)

theorem HistoryProgram.with_binary {m : Nat} {Γ : Context m} {history w z depth free : Fin m}
    (parent : HistoryProgram Γ history w z depth free) (kind : Fin 4) (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry history)) (actual a b : Fin m)
    (same : Derives Γ (.equal actual parent.compiled))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w a b actual)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      ∀ move : (∀ {P}, Derives Γ P → Derives Δ (P.rename r)),
      ∀ pair : HistoryBinary Δ (r history) (r w) (r z) (r depth) (r free) (parent.map r move) kind,
      Derives Δ (.equal (r a) pair.left.compiled) → Derives Δ (.equal (r b) pair.right.compiled) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine parent.with_binary_source kind zf hw checked actual a b same head out ?_
  intro l Δ r zfAt move pair _ left right
  exact use r zfAt move pair left right

structure LWitnessShape {m : Nat} (Γ : Context m) (w root : Fin m) where
  witnessBody : Fin m
  ordinalBody : Fin m
  ordinalGuard : Fin m
  layerExists : Fin m
  layerBody : Fin m
  layerGuard : Fin m
  layerTest : Fin m
  witnessHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w witnessBody root)
  ordinalHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w ordinalBody witnessBody)
  ordinalPair : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w ordinalGuard layerExists ordinalBody)
  layerHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w layerBody layerExists)
  layerPair : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w layerGuard layerTest layerBody)

structure LWitnessHistory {m : Nat} (Γ : Context m) (history w z depth free root one two : Fin m)
    (shape : LWitnessShape Γ w root) (parent : HistoryProgram Γ history w z depth free) where
  witness : HistoryBinder Γ history w z depth free parent
  ordinal : HistoryBinder Γ history w z (witness.fields 1) free witness.child
  ordinalAnd : HistoryConjunction Γ history w z (ordinal.fields 1) free ordinal.child
  layer : HistoryBinder Γ history w z (ordinal.fields 1) free ordinalAnd.right
  layerAnd : HistoryConjunction Γ history w z (layer.fields 1) free layer.child
  ordinalCode : Derives Γ (.equal shape.ordinalGuard ordinalAnd.left.compiled)
  layerCode : Derives Γ (.equal shape.layerGuard layerAnd.left.compiled)
  testCode : Derives Γ (.equal shape.layerTest layerAnd.right.compiled)
  ordinalScope : Derives Γ (.mem (witness.fields 1) w)
  layerScope : Derives Γ (.mem (ordinal.fields 1) w)
  witnessToOrdinal : Derives Γ (successor (ordinal.fields 3) (witness.fields 3))
  ordinalToLayer : Derives Γ (successor (layer.fields 3) (ordinal.fields 3))
  beforeOrdinal : Derives Γ (NaturalAdditionSyntax.sum w (witness.fields 3) one (ordinal.fields 3))
  beforeLayer : Derives Γ (NaturalAdditionSyntax.sum w (witness.fields 3) two (layer.fields 3))
  distinctOrdinal : Derives Γ (Formula.equal (witness.fields 3) (ordinal.fields 3)).neg
  distinctLayer : Derives Γ (Formula.equal (witness.fields 3) (layer.fields 3)).neg

theorem assignment_update_keeps_input {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w U R c old next index value : Fin m)
    (input : Derives Γ (existsEvaluationInputAt w U R c old))
    (inside : Derives Γ (.mem index w)) (member : Derives Γ (.mem value U))
    (update : Derives Γ (assignmentUpdate.rename (existsEvalSlots old index value next))) :
    Derives Γ (existsEvaluationInputAt w U R c next) := by
  let law := (existsEvaluationInputAt w U R c old).imp ((Formula.mem index w).imp ((Formula.mem value U).imp
    ((assignmentUpdate.rename (existsEvalSlots old index value next)).imp (existsEvaluationInputAt w U R c next))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics (E M) _).mpr
    intro v valid hi hx atUpdate
    rw [DefinableMinimaChoice.realize_rename, existsEvalSlots_comp] at atUpdate
    have frame := (exists_evaluation_input_at_realizes hM w U R c old v).mp valid
    let I := KuratowskiZF.interpretation hM
    have graph := (assignment_update_realizes hM (existsEvalSlots (v old) (v index) (v value) (v next))).mp atUpdate
    exact (exists_evaluation_input_at_realizes hM w U R c next v).mpr ⟨frame.1, graph.function_l I frame.2 hi hx⟩
  have proof := of_eq (Reverse.source_rename_id law) (specialize_native zf w law id cert)
  exact .impE (.impE (.impE (.impE proof input) inside) member) update

end LWitnessHistory


end PPAC.Migration.ForcingSeparationTrace
