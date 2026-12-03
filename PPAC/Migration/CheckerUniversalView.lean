import PPAC.Migration.CheckerProgram
import PPAC.Migration.CheckerSubsetTemplate

namespace PPAC.Migration.CheckerUniversalView
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram CheckerSubsetTemplate ForcingSeparationTrace
open HornBinderSyntax (old slot)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Compact (w b free root a : (V).Domain) := ∃ s : Template (V).Domain, Layout (M := M) w b free root s ∧
  ∀ Q B c t, SetTheory.Internal.Smdl_d I c Q B → (V).IsSetFunctionFromTo I t w Q →
    (SetTheory.Internal.Satisfies_d I w c a t ↔ Value hM s Q B t)

structure Ordinary (w z b free body a width : (V).Domain) (child : Entry (M := M)) : Prop where
  omega : child.v child.w = w
  zero : child.v child.z = z
  free_scope : child.v child.free = free
  step : (V).SuccessorOf (child.v child.b) b
  matrix : child.root = body
  sum : HenkinIndex.Sum (M := M) w free b width
  eval : ∀ Q B c t, SetTheory.Internal.Smdl_d I c Q B → (V).IsSetFunctionFromTo I t w Q →
    (SetTheory.Internal.Satisfies_d I w c a t ↔ ∀ x g, (V).mem x Q → SetTheory.Internal.Senv_update_d I t width x g →
      SetTheory.Internal.Satisfies_d I w c child.code g)

include hM
theorem body_unique {w x y n} (ow : ConstructibleParameters.omegaValue (V).mem w) (left : AllHead (M := M) w x n)
    (right : AllHead (M := M) w y n) : x = y := by
  let v : Fin 4 → (V).Domain := w ::: x ::: y ::: n ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxLogicalFields.single_fields (SourceInterpretation.zf hM v) 9 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((all_at v 0 1 3).mpr left))
    (.hyp ((all_at v 0 2 3).mpr right)))

private theorem at_body (e : Entry (M := M)) (body : Fin e.m)
    (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w)) (ez : ∀ x, ¬ (V).mem x (e.v e.z))
    (fw : (V).mem (e.v e.free) (e.v e.w)) (hd : AllHead (M := M) (e.v e.w) (e.v body) e.root) :
    Compact hM (e.v e.w) (e.v e.b) (e.v e.free) e.root e.code ∨
    ∃ width child, Ordinary hM (e.v e.w) (e.v e.z) (e.v e.b) (e.v e.free) (e.v body) e.code width child := by
  have raw := SourceInterpretation.read e.v (universal_or_subset_donor_history (SourceInterpretation.zf hM e.v)
    e.H e.prog.node e.prog.output body (.hyp ((ConstructibleParameters.omega_at _ e.v e.w).mpr ow))
    (.hyp ((all_at e.v e.w body e.prog.compiled).mpr hd)) (.hyp e.checked) e.prog.present)
  rcases raw with compact | standard
  · left
    rw [subsetDonorEvidence_at] at compact
    obtain ⟨v,keep,row⟩ := CheckerAtomReading.unpack 10 compact
    let r := @old e.m 10
    have o (i) : v (r i) = e.v i := keep i
    have out := from_row hM v (r ∘ e.prog.node) (r ∘ e.prog.output) (slot 10)
      (show ConstructibleParameters.omegaValue (V).mem (v (r e.w)) by rw [o]; exact ow)
      (show (V).mem (v (r e.free)) (v (r e.w)) by rw [o,o]; exact fw)
      (show ∀ x, ¬ (V).mem x (v (r e.z)) by rw [o]; exact ez) row
    change Compact hM (v (r e.w)) (v (r e.b)) (v (r e.free)) (v (r e.prog.compiled)) (v (r (e.prog.output 0))) at out
    simpa only [o,Entry.root,Entry.code] using out
  · right
    obtain ⟨v,keep,row⟩ := CheckerAtomReading.unpack 8 standard
    let r := @old e.m 8
    let f := @slot e.m 8
    let prog : Fin 4 → Fin (e.m+8) := fun i => f (i.natAdd 4)
    have localRow : Source.Formula.Realize (V).mem v (localBindingDonorRow true (r ∘ e.prog.node) (r ∘ e.prog.output) f) := row.1
    have checked := CheckerAtomReading.move r keep e.checked
    rw [donorHistoryChecked_rename] at checked
    let childProg : HistoryProgram (SourceInterpretation.valuation (V).mem v) (r e.H) (r e.w) (r e.z) (f 1) (r e.free) :=
      ⟨f 0,f 2,prog,.hyp row.2,.hyp localRow.2.1.1⟩
    let child : Entry (M := M) := ⟨v,r e.w,r e.z,f 1,r e.free,r e.H,childProg,checked⟩
    have o (i) : v (r i) = e.v i := keep i
    have su := (HenkinRebase.succ_at hM v (f 1) (r e.b)).mp localRow.1.2.2.1
    have all := (all_at v (r e.w) (f 2) (r e.prog.compiled)).mp localRow.1.2.2.2.2.2.1
    have sum := (HenkinIndex.sum_at v (r e.w) (r e.free) (r e.b) (f 3)).mp localRow.1.2.2.2.2.2.2
    simp only [o] at su all sum
    have ev : Source.Formula.Realize (V).mem v (forallEvaluation.rename
      (existsEvalSlots (r e.w) (prog 0) (f 3) (r (e.prog.output 0)))) := localRow.2.2.2.2
    rw [DefinableMinimaChoice.realize_rename,existsEvalSlots_comp] at ev
    have evaluate := (forall_evaluation_realizes hM _ _ _ _).mp ev
    simp only [o] at evaluate
    exact ⟨v (f 3),child,⟨o _,o _,o _,su,body_unique hM ow all hd,sum,evaluate⟩⟩

theorem classify (e : Entry (M := M)) (body : (V).Domain)
    (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w)) (ez : ∀ x, ¬ (V).mem x (e.v e.z))
    (fw : (V).mem (e.v e.free) (e.v e.w)) (hd : AllHead (M := M) (e.v e.w) body e.root) :
    Compact hM (e.v e.w) (e.v e.b) (e.v e.free) e.root e.code ∨
    ∃ width child, Ordinary hM (e.v e.w) (e.v e.z) (e.v e.b) (e.v e.free) body e.code width child := by
  simpa only [Entry.extend_w,Entry.extend_z,Entry.extend_b,Entry.extend_free,Entry.extend_root,Entry.extend_code,Entry.extend_last]
    using at_body hM (e.extend body) (Fin.last e.m) (by simpa only [Entry.extend_w] using ow)
      (by simpa only [Entry.extend_z] using ez) (by simpa only [Entry.extend_w,Entry.extend_free] using fw)
      (by simpa only [Entry.extend_w,Entry.extend_root,Entry.extend_last] using hd)

end PPAC.Migration.CheckerUniversalView
