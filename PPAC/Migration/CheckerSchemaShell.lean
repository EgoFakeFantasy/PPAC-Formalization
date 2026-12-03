import PPAC.Migration.CheckerSchemaClosure
import PPAC.Migration.CheckerPointMembership

namespace PPAC.Migration.CheckerSchemaShell
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment CheckerProgram CheckerPointOpening
open ForcingSeparationTrace (binaryTruth)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

noncomputable def next (b : (V).Domain) := Classical.choose (KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) b)
theorem next_spec (b : (V).Domain) : (V).SuccessorOf (next hM b) b := Classical.choose_spec (KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) b)

def Slot (w b t : (V).Domain) (k : Nat) (X : (V).Domain) :=
  ∃ pos idx d, (V).mem pos b ∧ (V).PairMember I pos X t ∧ Num (M := M) k idx ∧
    (V).SuccessorOf d idx ∧ (V).mem d w ∧ (V).mem pos w ∧ HenkinIndex.Sum (M := M) w pos d b

theorem fresh {w z b t u X} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (bw : (V).mem b w) (up : SetTheory.Internal.Senv_update_d I t b X u) : Slot hM w (next hM b) u 0 X := by
  let v : Fin 3 → (V).Domain := w ::: b ::: z ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have empty : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.empty 2) := .hyp ez
  have zw := SourceInterpretation.read v (OmegaStructureAlgebra.zero_member 0 2 (ZFContext.arithmetic zf).base.extensionality hw empty)
  have neutral := (HenkinIndex.sum_at v 0 1 2 1).mp (SourceInterpretation.read v (ZFArithmetic.add_zero zf 0 1 2 hw (.hyp bw) empty))
  obtain ⟨one,succ,nat⟩ := (ForcingSeparationTrace.source_omega hM v 0 ow).1.2 z zw
  exact ⟨b,z,one,(next_spec hM b).predecessor_mem,(up.2 b X).mpr (Or.inl ⟨rfl,rfl⟩),ez,succ,nat,bw,
    CheckerSubsetSlots.sum_succ hM ow bw zw neutral succ (next_spec hM b)⟩

theorem shift {w b t u X Y k} (ow : ConstructibleParameters.omegaValue (V).mem w) (atX : Slot hM w b t k X)
    (up : SetTheory.Internal.Senv_update_d I t b Y u) : Slot hM w (next hM b) u (k+1) X := by
  obtain ⟨p,j,d,pb,px,num,sj,dw,pw,sum⟩ := atX
  let v := w ::: d ::: j ::: Fin.elim0
  have nd := (num_at v (k+1) 1).mp (SourceInterpretation.read v (SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem v) k 1 2
    (.hyp ((num_at v k 2).mpr num)) (.hyp ((HenkinRebase.succ_at hM v 1 2).mpr sj))))
  have hw := ForcingSeparationTrace.source_omega hM v 0 ow
  obtain ⟨D,sd,inD⟩ := hw.1.2 d dw
  have ne : p ≠ b := fun e => KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) b (e ▸ pb)
  exact ⟨p,d,D,((next_spec hM b) p).mpr (Or.inl pb),(up.2 p X).mpr (Or.inr ⟨ne,px⟩),nd,sd,inD,pw,
    CheckerSubsetSlots.sum_succ hM ow pw dw sum sd (next_spec hM b)⟩

/-- The finite outer syntax shared by the two native schema templates. Holes retain arbitrary internal codes. -/
inductive Fragment : Nat → Type
  | hole {n} (i : Fin 3) : Fragment n
  | member {n} (k : Fin (n+1)) : Fragment (n+1)
  | binary {n} (k : Fin 4) (p q : Fragment n) : Fragment n
  | binder {n} (all_ : Bool) (p : Fragment (n+1)) : Fragment n

def expr {n} : Fragment n → ObjectHorn.Expr 3
  | .hole i => .var i
  | .member k => ForcingCollectionPoint.boundMember k.val
  | .binary k p q => .node (.literal (SyntaxLogicalSyntax.binaryTag k)) [expr p,expr q]
  | .binder all_ p => .node (.literal (SyntaxLogicalSyntax.quantifierTag all_)) [expr p]

def separation : Fragment 0 := .binder true (.binder false (.binder true (.binary 3 (.member 1) (.binary 0 (.member 2) (.hole 0)))))
def collection : Fragment 0 := .binder true (.binary 2 (.binder true (.binary 2 (.member 1) (.binder false (.hole 0))))
  (.binder false (.binder true (.binary 2 (.member 2) (.binder false (.binary 0 (.member 2) (.hole 1)))))))

theorem separation_expr : expr separation = SchemaAxiomAssembly.coreProgram false := rfl
theorem collection_expr : expr collection = SchemaAxiomAssembly.coreProgram true := rfl

def meaning (w z c Q S : (V).Domain) (holes : Fin 3 → (V).Domain) :
    {k : Nat} → Fragment k → (Fin k → (V).Domain) → (V).Domain → (V).Domain → Prop
  | _, .hole i, _, b, t => Read (M := M) true w z b z (holes i) c t
  | _, .member k, vals, _, _ => (V).PairMember I (vals 0) (vals k) S
  | _, .binary i p q, vals, b, t => binaryTruth i (meaning w z c Q S holes p vals b t) (meaning w z c Q S holes q vals b t)
  | _, .binder all_ p, vals, b, t =>
    if all_ then ∀ X u, (V).mem X Q → SetTheory.Internal.Senv_update_d I t b X u → meaning w z c Q S holes p (X ::: vals) (next hM b) u
    else ∃ X u, (V).mem X Q ∧ SetTheory.Internal.Senv_update_d I t b X u ∧ meaning w z c Q S holes p (X ::: vals) (next hM b) u

private theorem evaluate {w z c Q S} {holes : Fin 3 → (V).Domain} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (nat : ∀ i, (V).mem (holes i) w) (model : SetTheory.Internal.Smdl_d I c Q S)
    {k} (p : Fragment k) {b n t} (val : Value (M := M) (expr p) w holes n) (ty : HenkinRebase.Typed (M := M) w b z n)
    (fn : (V).IsSetFunctionFromTo I t w Q) (vals : Fin k → (V).Domain) (slots : ∀ i, Slot hM w b t i.val (vals i)) :
    Read (M := M) true w z b z n c t ↔ meaning hM w z c Q S holes p vals b t := by
  induction p generalizing b n t with
  | hole i =>
    have eq : n = holes i := val.2
    exact eq ▸ Iff.rfl
  | member k =>
    obtain ⟨l,j,d,_,lx,j0,sd,dw,lw,ls⟩ := slots 0
    obtain ⟨r,k',e,_,ry,nk,se,ew,rw',rs⟩ := slots k
    obtain ⟨x,y,vx,vy,sym,_,mem⟩ := CheckerPointMembership.source_operands hM k.val ow ez nk nat val
    have same : j = z := (ModelTransfer.extensionality hM).eq_of_same_members j z
      (fun a => ⟨fun h => False.elim (j0 a h),fun h => False.elim (ez a h)⟩)
    subst j
    exact CheckerQuotient.member_reading hM ow ez ty ⟨sym,mem⟩ ⟨lw,z,d,vx,sd,dw,ls⟩ ⟨rw',k',e,vy,se,ew,rs⟩ model fn lx ry
  | binary i p q left right =>
    obtain ⟨x,y,head,vl,vr⟩ := binary_values hM i (expr p) (expr q) ow nat val
    obtain ⟨tx,ty'⟩ := binary_types hM i ow head ty
    exact (CheckerQuotient.binary_reading hM i ow ez ty head model fn).trans
      (ForcingSeparationTrace.binary_truth_congr i (left vl tx fn vals slots) (right vr ty' fn vals slots))
  | binder all_ p ih =>
    obtain ⟨x,head,row⟩ := binder_value hM all_ (expr p) ow nat val
    have sd := next_spec hM b
    have child := HenkinQuotientTruth.quantified_body_type hM all_ ow sd head ty
    let v := w ::: b ::: z ::: n ::: Fin.elim0
    have bw : (V).mem b w := SourceInterpretation.read v (Source.Derives.conjL (Source.Derives.conjR
      (FormulaCodeProperties.guards (Γ := SourceInterpretation.valuation (V).mem v) 0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr ty)))))
    have point {X u} (xQ : (V).mem X Q) (changed : SetTheory.Internal.Senv_update_d I t b X u) :=
      ih row child (changed.function_l I fn bw xQ) (X ::: vals)
        (fun i => Fin.cases (fresh hM ow ez bw changed) (fun j => shift hM ow (slots j) changed) i)
    cases all_ with
    | true =>
      apply (CheckerQuotient.universal_reading hM ow ez ty sd head model fn).trans
      exact ⟨fun h X u xQ up => (point xQ up).mp (h X u xQ up),fun h X u xQ up => (point xQ up).mpr (h X u xQ up)⟩
    | false =>
      apply (CheckerQuotient.exists_reading hM ow ez ty sd head model fn).trans
      exact exists_congr fun X => exists_congr fun u => and_congr_right fun xQ => and_congr_right fun up => point xQ up

theorem at_root (isCollection : Bool) {w z c Q S holes b n t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (nat : ∀ i, (V).mem (holes i) w) (model : SetTheory.Internal.Smdl_d I c Q S)
    (row : Value (M := M) (SchemaAxiomAssembly.coreProgram isCollection) w holes n) (ty : HenkinRebase.Typed (M := M) w b z n)
    (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ meaning hM w z c Q S holes (if isCollection then collection else separation) Fin.elim0 b t := by
  cases isCollection with
  | false => exact evaluate hM ow ez nat model separation row ty fn Fin.elim0 (fun i => i.elim0)
  | true => exact evaluate hM ow ez nat model collection row ty fn Fin.elim0 (fun i => i.elim0)

end PPAC.Migration.CheckerSchemaShell
