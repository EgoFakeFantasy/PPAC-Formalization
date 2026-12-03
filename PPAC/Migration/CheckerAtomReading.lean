import PPAC.Migration.CheckerAtomEvaluation

namespace PPAC.Migration.CheckerAtomReading
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal ForcingSeparationTrace CheckerAtomEvaluation
open HornBinderSyntax (old slot existsMany)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

theorem unpack {A : Type} {E : A → A → Prop} {m} (k : Nat) {v : Fin m → A} {p : Source.Formula (m+k)}
    (h : Source.Formula.Realize E v (existsMany k p)) :
    ∃ e : Fin (m+k) → A, (∀ i, e (old k i) = v i) ∧ Source.Formula.Realize E e p := by
  induction k with
  | zero => exact ⟨v,fun _ => rfl,h⟩
  | succ k ih =>
    obtain ⟨u,keep,x,hx⟩ := ih (p := .ex p) h
    exact ⟨Fin.lastCases x u,fun i => (Fin.lastCases_castSucc ..).trans (keep i),hx⟩

theorem move {A : Type} {E : A → A → Prop} {m l} {v : Fin m → A} {e : Fin l → A} (r : Fin m → Fin l)
    (keep : ∀ i, e (r i) = v i) {p} (h : Source.Formula.Realize E v p) :
    Source.Formula.Realize E e (p.rename r) := by
  rw [DefinableMinimaChoice.realize_rename,show (fun i => e (r i)) = v from funext keep]
  exact h

theorem from_history {m ar} (v : Fin m → (V).Domain) (eq : Bool) (H : Fin m) (node : Fin 6 → Fin m)
    (prog : Fin 4 → Fin m) (args : Fin ar → Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v (node 0)))
    (hd : Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) (node 0) args (node 5)))
    (checked : Source.Formula.Realize (V).mem v (donorHistoryChecked donorCheckedEntry H))
    (present : Source.Formula.Realize (V).mem v (donorHistoryHas H node prog))
    (typed : Source.Formula.Realize (V).mem v (programCode.rename (codeSlots (node 0) (prog 0) (prog 1) (prog 2) (prog 3)))) :
    Run hM eq (v (node 0)) (v (node 3)) (v (node 4)) (v (node 5)) (v (prog 0)) := by
  have all := SourceInterpretation.read v (checked_atom_row (SourceInterpretation.zf hM v) eq H node prog args
    (.hyp ((ConstructibleParameters.omega_at _ v (node 0)).mpr ow)) (.hyp hd) (.hyp checked) (.hyp present))
  obtain ⟨e,keep,row⟩ := unpack 10 all
  have next := move (old 10) keep typed
  rw [SourceAlgebra.rename_comp,codeSlots_comp] at next
  simpa only [Function.comp_apply,keep] using of_row hM e eq (old 10 ∘ node) (old 10 ∘ prog) (slot 10) next row

theorem registered {m ar} (v : Fin m → (V).Domain) (eq : Bool) (node : Fin 6 → Fin m)
    (prog : Fin 4 → Fin m) (args : Fin ar → Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v (node 0)))
    (hd : Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) (node 0) args (node 5)))
    (record : Source.Formula.Realize (V).mem v (bodyDonorAt compiledDonorHistoryEvidence node prog)) :
    Run hM eq (v (node 0)) (v (node 3)) (v (node 4)) (v (node 5)) (v (prog 0)) := by
  have hist := record.2
  rw [compiledDonorHistoryEvidence_at] at hist
  obtain ⟨H,checked,present⟩ := hist
  let e := Fin.lastCases (motive := fun _ => (V).Domain) H v
  have keep (i : Fin m) : e i.castSucc = v i := Fin.lastCases_castSucc ..
  have head := move Fin.castSucc keep hd
  rw [SyntaxNodeSyntax.constructor_rename] at head
  have typed := move Fin.castSucc keep record.1
  rw [SourceAlgebra.rename_comp,codeSlots_comp] at typed
  simpa only [Function.comp_apply,keep] using from_history hM e eq (Fin.last m) (Fin.castSucc ∘ node)
    (Fin.castSucc ∘ prog) (Fin.castSucc ∘ args) (by simpa only [Function.comp_apply,keep] using ow) head checked present typed

theorem reading {m ar} (v : Fin m → (V).Domain) (eq bit : Bool) (w z b free root c t : Fin m)
    (args : Fin ar → Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (hd : Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) w args root))
    (hit : Source.Formula.Realize (V).mem v (CheckerBinary.reads bit w z b free root c t)) :
    ∃ a, Run hM eq (v w) (v b) (v free) (v root) a ∧
      (if bit then SetTheory.Internal.Satisfies_d I (v w) (v c) a (v t) else ¬ SetTheory.Internal.Satisfies_d I (v w) (v c) a (v t)) := by
  obtain ⟨e,keep,row⟩ := unpack 5 hit
  let r : Fin m → Fin (m+5) := old 5
  let node := bodyTraceSlots (r w) (r z) (slot 5 0) (r b) (r free) (r root)
  let prog : Fin 4 → Fin (m+5) := fun j => slot 5 j.succ
  have rr : Source.Formula.Realize (V).mem e (bodyDonorAt compiledDonorHistoryEvidence node prog) := row.1
  have head := move r keep hd
  rw [SyntaxNodeSyntax.constructor_rename] at head
  have run := registered hM e eq node prog (r ∘ args) (show ConstructibleParameters.omegaValue (V).mem (e (r w)) by rw [keep w]; exact ow) head rr
  change Run hM eq (e (r w)) (e (r b)) (e (r free)) (e (r root)) (e (slot 5 1)) at run
  refine ⟨e (slot 5 1),by simpa only [r,keep] using run,?_⟩
  have truth := (assignment_root_truth_realizes hM (r w) (r c) (slot 5 1) (r t) e)
  simp only [r,keep] at truth
  cases bit with
  | true => exact truth.mp row.2
  | false => exact fun h => row.2 (truth.mpr h)

open Source SourceAlgebra OmegaSyntax CheckerBinary

/-- Even when the positive and negative readings chose different raw source
trees and different instruction tables, the original atom shares its two
assignment slots and its quotient relation. -/
theorem coherent_atom {m ar} {Γ : Context m} (zf : ZFContext.Evidence Γ) (eq : Bool)
    (w z b free root Q B c t : Fin m) (args : Fin ar → Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w))
    (hd : Derives Γ (SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) w args root))
    (assigned : Derives Γ (existsEvaluationInputAt w Q B c t)) : Derives Γ (coherent w z b free root c t) := by
  let law := (omega w).imp ((Formula.mem b w).imp ((SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) w args root).imp
    ((existsEvaluationInputAt w Q B c t).imp (coherent w z b free root c t))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro N hN
    apply (Translation.realizes_sentence N _).mpr
    apply (GodelDefOutput.close_semantics _ _).mpr
    intro v ow bw head input pos neg
    have omega := (ConstructibleParameters.omega_at _ v w).mp ow
    have valid := (exists_evaluation_input_at_realizes hN w Q B c t v).mp input
    obtain ⟨a,first,yes⟩ := reading hN v eq true w z b free root c t args omega head pos
    obtain ⟨a',second,no⟩ := reading hN v eq false w z b free root c t args omega head neg
    exact no ((CheckerAtomEvaluation.compare hN eq omega bw first second valid.1 valid.2).mp yes)
  have rule := SyntaxRenameQuerySyntax.of_eq (Reverse.source_rename_id law) (specialize_native zf w law id cert)
  exact .impE (.impE (.impE (.impE rule hw) hb) hd) assigned

end PPAC.Migration.CheckerAtomReading
