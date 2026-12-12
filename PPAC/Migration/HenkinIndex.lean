import PPAC.Migration.HenkinDomain
import PPAC.Migration.SourceInterpretation

namespace PPAC.Migration.HenkinIndex
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
private abbrev cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:60 " ::: " => cons

def Sum (w r k d : (V).Domain) := Source.Formula.Realize (V).mem (w ::: r ::: k ::: d ::: Fin.elim0)
  (NaturalAdditionSyntax.sum 0 1 2 3)

theorem sum_at {n} (v : Fin n → (V).Domain) (w r k d : Fin n) :
    Source.Formula.Realize (V).mem v (NaturalAdditionSyntax.sum w r k d) ↔ Sum (M := M) (v w) (v r) (v k) (v d) := by
  let f : Fin 4 → Fin n := w ::: r ::: k ::: d ::: Fin.elim0
  have e := NaturalAdditionSyntax.sum_rename (0 : Fin 4) 1 2 3 f
  change _ = NaturalAdditionSyntax.sum w r k d at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  have eq : (fun i => v (f i)) = v w ::: v r ::: v k ::: v d ::: Fin.elim0 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i
  rw [eq]
  rfl

section
include hM

theorem sum_unique {w b free i j} (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (l : Sum (M := M) w free b i) (r : Sum (M := M) w free b j) : i = j := by
  let v : Fin 5 → (V).Domain := w ::: free ::: b ::: i ::: j ::: Fin.elim0
  exact SourceInterpretation.read v (ZFArithmetic.add_unique (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp bw)
    (.hyp ((sum_at v 0 1 2 3).mpr l)) (.hyp ((sum_at v 0 1 2 4).mpr r)))

theorem sum_comm {w a b y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (bw : (V).mem b w) (hy : Sum (M := M) w a b y) : Sum (M := M) w b a y := by
  let v := w ::: a ::: b ::: y ::: Fin.elim0
  exact (sum_at v 0 2 1 3).mp (SourceInterpretation.read v (ZFArithmetic.add_commute (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp bw) (.hyp ((sum_at v 0 1 2 3).mpr hy))))

theorem sum_zero_right {w a z} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (ez : ∀ x, ¬ (V).mem x z) : Sum (M := M) w a z a := by
  let v := w ::: a ::: z ::: Fin.elim0
  exact (sum_at v 0 1 2 1).mp (SourceInterpretation.read v (ZFArithmetic.add_zero (SourceInterpretation.zf hM v) 0 1 2
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp ez)))

theorem sum_zero_left {w a z} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (zw : (V).mem z w) (ez : ∀ x, ¬ (V).mem x z) : Sum (M := M) w z a a :=
  sum_comm hM ow aw zw (sum_zero_right hM ow aw ez)

theorem sum_zero_left_of_typed {w a z p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (ht : HenkinRebase.Typed (M := M) w a z p) : Sum (M := M) w z a a := by
  have scopes := (SourceInterpretation.typed_guards ht).2
  exact sum_zero_left hM ow scopes.1 scopes.2 ez

theorem successor_mem_omega {w a A} (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (su : (V).SuccessorOf A a) : (V).mem A w := by
  let v := w ::: a ::: A ::: Fin.elim0
  exact SourceInterpretation.read v (OmegaStructureAlgebra.successor_member 0 2 1 (ZFContext.arithmetic (SourceInterpretation.zf hM v)).base.extensionality
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr su)))
end

/-- At scope B the variable of permanent name r has index k precisely
when the predecessor of B is r+k. -/
def Index (w r B k : (V).Domain) := (V).mem k w ∧ ∃ d, (V).mem d w ∧ (V).SuccessorOf B d ∧ Sum (M := M) w r k d

def index_m {n} (w r B k : Fin n) : Project.Formula 1 n := .conj (.mem (.bound k) (.bound w))
  (.existsE (.conj (.mem .newest (.bound w.succ))
    (.conj (Project.Formula.isSuccessor (.bound B.succ) .newest)
      (ProjectSyntax.encode id (NaturalAdditionSyntax.sum w.succ r.succ k.succ 0)))))

@[simp] theorem index_closed {n} (w r B k : Fin n) : (index_m w r B k).FreeClosed := by
  simp -implicitDefEqProofs [index_m,Definitional.Formula.FreeClosed,Project.Formula.isSuccessor,ProjectSyntax.freeClosed]

include hM in
theorem index_at {n} (v : Env V n) (w r B k : Fin n) : Project.Formula.satisfies v (index_m w r B k) ↔
    Index (M := M) (v.bound w) (v.bound r) (v.bound B) (v.bound k) := by
  simp only [index_m,Index,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_isSuccessor_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),sum_at]
  rfl

attribute [local irreducible] NaturalAdditionSyntax.sum
include hM

theorem exists_index {w r B} (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem B w) (rb : (V).mem r B) :
    ∃ k, Index (M := M) w r B k := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨d,dw,su⟩ := hw.exists_predecessor_of_mem_of_nonempty zf bw ⟨r,rb⟩
  have rw' := (hw.isOrdinal zf).transitive B bw r rb
  have le : r = d ∨ (V).mem r d := ((su r).mp rb).elim Or.inr (fun e => Or.inl (zf.1.eq_of_same_members r d e))
  let v : Fin 3 → (V).Domain := w ::: r ::: d ::: Fin.elim0
  have result := SourceInterpretation.read v (NaturalDifference.exists_of_below (SourceInterpretation.zf hM v) 0 1 2
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp dw) (.hyp le))
  simp -implicitDefEqProofs only [NaturalDifferenceSyntax.existsDifference,NaturalDifferenceSyntax.witness,
    Source.Formula.Realize,sum_at,Fin.lastCases_castSucc,Fin.lastCases_last] at result
  obtain ⟨k,kw,sk⟩ := result
  exact ⟨k,kw,d,dw,su,sk⟩

theorem at_birth {w z r B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (rw' : (V).mem r w) (su : (V).SuccessorOf B r) : Index (M := M) w r B z := by
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨e,empty,ew⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.1
  obtain rfl := zf.1.eq_of_same_members z e (fun t => ⟨fun a => False.elim (ez t a),fun a => False.elim (empty t a)⟩)
  let v : Fin 3 → (V).Domain := w ::: r ::: z ::: Fin.elim0
  have sum := SourceInterpretation.read v (ZFArithmetic.add_zero (SourceInterpretation.zf hM v) 0 1 2
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp ez))
  exact ⟨ew,r,rw',su,(sum_at v 0 1 2 1).mp sum⟩

theorem next {w r B k C K} (ow : ConstructibleParameters.omegaValue (V).mem w) (rw' : (V).mem r w)
    (bw : (V).mem B w) (kw : (V).mem K w) (sB : (V).SuccessorOf C B) (sk : (V).SuccessorOf K k)
    (idx : Index (M := M) w r B k) : Index (M := M) w r C K := by
  obtain ⟨ki,d,_,sd,sum⟩ := idx
  let v : Fin 6 → (V).Domain := w ::: r ::: k ::: K ::: d ::: B ::: Fin.elim0
  have out := SourceInterpretation.read v (ZFArithmetic.add_succ_backward (SourceInterpretation.zf hM v) 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp ki)
    (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr sk)) (.hyp ((sum_at v 0 1 2 4).mpr sum))
    (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sd)))
  exact ⟨kw,B,bw,sB,(sum_at v 0 1 3 5).mp out⟩

theorem bound {w r B k} (ow : ConstructibleParameters.omegaValue (V).mem w) (rw' : (V).mem r w)
    (idx : Index (M := M) w r B k) : (V).mem k B := by
  obtain ⟨kw,d,_,sd,sum⟩ := idx
  let v : Fin 4 → (V).Domain := w ::: r ::: k ::: d ::: Fin.elim0
  have h := SourceInterpretation.read v (GodelPairArithmetic.sum_right_bound (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp kw) (.hyp ((sum_at v 0 1 2 3).mpr sum)))
  change k = d ∨ (V).mem k d at h
  exact (sd k).mpr (h.elim (fun eq => Or.inr (eq ▸ (fun _ => Iff.rfl))) Or.inl)

theorem unique {w r B k l} (ow : ConstructibleParameters.omegaValue (V).mem w) (rw' : (V).mem r w)
    (left : Index (M := M) w r B k) (right : Index (M := M) w r B l) : k = l := by
  obtain ⟨kw,d,dw,sd,sk⟩ := left
  obtain ⟨lw,e,ew,se,sl⟩ := right
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have same : d = e := by
    rcases (hw.isOrdinal zf).wellOrder.linear.compare d dw e ew with eq | de | ed
    · exact zf.1.eq_of_same_members d e eq
    · have eb := (se e).mpr (Or.inr (fun _ => Iff.rfl))
      rcases (sd e).mp eb with ed | eq
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP zf) e ((hw.members_areOrdinals zf e ew).transitive d de e ed))
      · exact (zf.1.eq_of_same_members e d eq).symm
    · have db := (sd d).mpr (Or.inr (fun _ => Iff.rfl))
      rcases (se d).mp db with de | eq
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP zf) d ((hw.members_areOrdinals zf d dw).transitive e ed d de))
      · exact zf.1.eq_of_same_members d e eq
  subst e
  let v : Fin 5 → (V).Domain := w ::: r ::: d ::: k ::: l ::: Fin.elim0
  exact SourceInterpretation.read v (NaturalDifference.unique (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp kw) (.hyp lw)
    (.hyp ((sum_at v 0 1 3 2).mpr sk)) (.hyp ((sum_at v 0 1 4 2).mpr sl)))

end PPAC.Migration.HenkinIndex
