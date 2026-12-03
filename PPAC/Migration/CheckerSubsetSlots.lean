import PPAC.Migration.CheckerAtomReading

namespace PPAC.Migration.CheckerSubsetSlots
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms CheckerAtomEvaluation
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def Shift (w oldTerm newTerm : (V).Domain) : Prop :=
  ∃ j k, VariableCode (M := M) true w j oldTerm ∧ (V).SuccessorOf k j ∧ VariableCode (M := M) true w k newTerm

include hM
theorem shift_at {m} (v : Fin m → (V).Domain) (w x y : Fin m)
    (h : Source.Formula.Realize (V).mem v (ProjectBoundShiftSyntax.shifted w x y)) :
    Shift (M := M) (v w) (v x) (v y) := by
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 2 h
  let old := @HornBinderSyntax.old m 2
  let s := @HornBinderSyntax.slot m 2
  have first := (variable_at e true (old w) (s 0) (old x)).mp row.1
  have step := (HenkinRebase.succ_at hM e (s 1) (s 0)).mp row.2.1
  have last := (variable_at e true (old w) (s 1) (old y)).mp row.2.2
  exact ⟨e (s 0),e (s 1),by simpa only [old,keep] using first,step,by simpa only [old,keep] using last⟩

theorem sum_succ {w p d lim D L} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (pw : (V).mem p w) (dw : (V).mem d w) (sum : HenkinIndex.Sum (M := M) w p d lim)
    (sd : (V).SuccessorOf D d) (sl : (V).SuccessorOf L lim) : HenkinIndex.Sum (M := M) w p D L := by
  let v : Fin 6 → (V).Domain := w ::: p ::: d ::: D ::: lim ::: L ::: Fin.elim0
  exact (HenkinIndex.sum_at v 0 1 3 5).mp (SourceInterpretation.read v (ZFArithmetic.add_succ_backward
    (SourceInterpretation.zf hM v) 0 1 2 3 4 5 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp pw) (.hyp dw) (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr sd))
    (.hyp ((HenkinIndex.sum_at v 0 1 2 4).mpr sum)) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sl))))

theorem inherited {w lim L x y p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (sl : (V).SuccessorOf L lim) (old : Position (M := M) w lim x p) (shift : Shift (M := M) w x y) :
    Position (M := M) w L y p := by
  obtain ⟨pw,j,d,orig,sd,dw,sum⟩ := old
  obtain ⟨k,K,hk,sK,newTerm⟩ := shift
  let v : Fin 4 → (V).Domain := w ::: j ::: k ::: x ::: Fin.elim0
  have jk : j = k := SourceInterpretation.read v (SyntaxVariableDecode.index_eq (SourceInterpretation.zf hM v) true 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((variable_at v true 0 1 3).mpr orig))
    (.hyp ((variable_at v true 0 2 3).mpr hk)))
  subst k
  obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members d K (fun t => (sd t).trans (sK t).symm)
  obtain ⟨D,next,Dw⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 d dw
  exact ⟨pw,d,D,newTerm,next,Dw,sum_succ hM ow pw dw sum next sl⟩

theorem fresh {w z lim L t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (lw : (V).mem lim w) (sl : (V).SuccessorOf L lim)
    (term : VariableCode (M := M) true w z t) : Position (M := M) w L t lim := by
  let v : Fin 3 → (V).Domain := w ::: lim ::: z ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have empty : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.empty 2) := .hyp ez
  have zw := SourceInterpretation.read v (OmegaStructureAlgebra.zero_member 0 2 (ZFContext.arithmetic zf).base.extensionality omega empty)
  have base := (HenkinIndex.sum_at v 0 1 2 1).mp (SourceInterpretation.read v (ZFArithmetic.add_zero zf 0 1 2 omega (.hyp lw) empty))
  obtain ⟨one,su,oneW⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 z zw
  exact ⟨lw,z,one,term,su,oneW,sum_succ hM ow lw zw base su sl⟩

end PPAC.Migration.CheckerSubsetSlots
