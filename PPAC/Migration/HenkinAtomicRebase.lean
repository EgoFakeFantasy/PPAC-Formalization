import PPAC.Migration.HenkinAtomicShift

namespace PPAC.Migration.HenkinAtomicRebase
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinRelations
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
private abbrev up {m} (x : Fin m) := x.succ.succ.succ

include hM
theorem in_scope {w r b t} (ow : ConstructibleParameters.omegaValue (V).mem w) (rw' : (V).mem r w)
    (nt : NameTerm (M := M) w r b t) : (V).mem r b := by
  obtain ⟨k,⟨kw,d,_,sd,sum⟩,_⟩ := nt
  let v : Fin 4 → (V).Domain := Fin.cases w (Fin.cases r (Fin.cases k (fun _ => d)))
  have le := SourceInterpretation.read v (GodelPairArithmetic.sum_left_bound (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp rw') (.hyp kw) (.hyp ((HenkinIndex.sum_at v 0 1 2 3).mpr sum)))
  change r = d ∨ (V).mem r d at le
  exact (sd r).mpr (le.elim (fun eq => Or.inr (eq ▸ (fun _ => Iff.rfl))) Or.inl)

theorem exists_atom (member : Bool) {w a b x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : Term (M := M) w a b x) (ty : Term (M := M) w a b y) :
    ∃ q, Atom (M := M) member w x y q ∧ HenkinRebase.Typed (M := M) w a b q := by
  cases member with
  | false => exact equality_exists hM ow tx ty
  | true =>
    obtain ⟨s,q,hs,hq,tq⟩ := member_exists hM ow tx ty
    exact ⟨q,⟨s,hs,hq⟩,tq⟩

def Operand (bound : Bool) (w a r b t : (V).Domain) : Prop := if bound then
  (V).mem r a ∧ VariableCode (M := M) true w r t else NameTerm (M := M) w r b t

private def operand_m {n} (bound : Bool) (w a r b t : Fin n) : Project.Formula 1 n := if bound then
  .conj (.mem (.bound r) (.bound a)) (ProjectSyntax.encode id (SyntaxVariableSyntax.code true w r t))
  else name_m w r b t

omit hM in
@[simp] private theorem operand_closed {n} (bound : Bool) (w a r b t : Fin n) : (operand_m bound w a r b t).FreeClosed := by
  cases bound <;> simp -implicitDefEqProofs [operand_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

private theorem operand_at {n} (v : Env V n) (bound : Bool) (w a r b t : Fin n) :
    Project.Formula.satisfies v (operand_m bound w a r b t) ↔
      Operand (M := M) bound (v.bound w) (v.bound a) (v.bound r) (v.bound b) (v.bound t) := by
  cases bound with
  | false => exact name_at hM v w r b t
  | true =>
    simp only [operand_m,Operand,if_true,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),variable_at]
    rfl

private theorem shift_operand (bound : Bool) {w a b B r x R S g h} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (bw : (V).mem b w) (Bw : (V).mem B w) (rw' : (V).mem r w) (su : (V).SuccessorOf B b)
    (f : HenkinAtomicShift.Frame (M := M) w a b B R S g h) (hx : Operand (M := M) bound w a r b x) :
    ∃ y, Operand (M := M) bound w a r B y ∧ Term (M := M) w a B y ∧ HenkinAtomicShift.Renamed (M := M) w g h a b a B x y := by
  cases bound with
  | false =>
    obtain ⟨y,hy⟩ := name_exists hM ow Bw ((su r).mpr (Or.inl (in_scope hM ow rw' hx)))
    exact ⟨y,hy,name_typed hM ow aw Bw rw' hy,HenkinAtomicShift.rename_name hM ow rw' bw su f hx hy⟩
  | true =>
    obtain ⟨ra,vx⟩ := hx
    let v : Fin 5 → (V).Domain := cons w (cons a (cons B (cons x (cons r Fin.elim0))))
    have typed := SourceInterpretation.read v (SyntaxTermSyntax.intro_term (Γ := SourceInterpretation.valuation (V).mem v)
      true 0 1 2 3 4 (.hyp ⟨⟨aw,Bw⟩,ra⟩) (.hyp ((variable_at v true 0 4 3).mpr vx)))
    exact ⟨x,⟨ra,vx⟩,(term_at v 0 1 2 3).mp typed,HenkinAtomicShift.rename_bound hM f ra vx⟩

private def reached {n} (member leftBound rightBound : Bool) (w a b p l r B : Fin n) : Project.Formula 1 n := .imp
  (.disj (Project.Formula.extensionalEq (.bound b) (.bound B)) (.mem (.bound b) (.bound B)))
  (.existsE (.existsE (.existsE (.conj (operand_m leftBound (up w) (up a) (up l) (up B) 2)
    (.conj (operand_m rightBound (up w) (up a) (up r) (up B) 1) (.conj (atom_m member (up w) 2 1 0)
      (HenkinRebase.rebase_m (up w) (up a) (up b) (up p) (up B) 0)))))))

/-- Weakening a mixed atom preserves bound indices and permanent names. -/
theorem rebase_operands {member leftBound rightBound : Bool} {w a b p l r x y B q}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (lw : (V).mem l w) (rw' : (V).mem r w) (nx : Operand (M := M) leftBound w a l b x) (ny : Operand (M := M) rightBound w a r b y)
    (head : Atom (M := M) member w x y p) (tp : HenkinRebase.Typed (M := M) w a b p)
    (rq : HenkinRebase.Rebased hM w a b p B q) :
    ∃ X Y, Operand (M := M) leftBound w a l B X ∧ Operand (M := M) rightBound w a r B Y ∧ Atom (M := M) member w X Y q := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let S := fun d => ∃ X Y Q, Operand (M := M) leftBound w a l d X ∧ Operand (M := M) rightBound w a r d Y ∧
    Atom (M := M) member w X Y Q ∧ HenkinRebase.Rebased hM w a b p d Q
  have init : S b := ⟨x,y,p,nx,ny,head,HenkinRebase.rebase_start hM ow tp⟩
  let v : Env V 6 := (((((⟨fun _ => w,fun _ => w⟩ : Env V 1).push a).push b).push p).push l).push r
  let φ : Project.UnarySchema 6 := ⟨reached member leftBound rightBound 6 5 4 3 2 1 0,by
    cases member <;> simp -implicitDefEqProofs [reached,operand_closed,atom_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  have all := hw.induction (fun d => b = d ∨ (V).mem b d → S d) (by
    obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ v w
    refine ⟨T,fun d => (cut d).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,reached,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq zf.1,Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_conj_iff,operand_at hM,atom_at hM,HenkinRebase.rebase_at hM]
    rfl) (by
    intro e empty le
    rcases le with rfl | lt
    · exact init
    · exact False.elim (empty b lt)) (by
    intro d dw ih e su le
    rcases le with rfl | lt
    · exact init
    have prev : b = d ∨ (V).mem b d := ((su b).mp lt).elim Or.inr (fun eq => Or.inl (zf.1.eq_of_same_members b d eq))
    obtain ⟨X,Y,P,hX,hY,hP,rP⟩ := ih prev
    obtain ⟨Q,rQ,sQ⟩ := HenkinRebase.rebase_next hM ow rP su
    have ew := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rQ)).1
    obtain ⟨R,A,g,h,f⟩ := HenkinAtomicShift.frame hM ow aw dw su
    obtain ⟨X',hx,typedX,sx⟩ := shift_operand hM leftBound ow aw dw ew lw su f hX
    obtain ⟨Y',hy,typedY,sy⟩ := shift_operand hM rightBound ow aw dw ew rw' su f hY
    obtain ⟨P',hp',_⟩ := exists_atom hM member ow typedX typedY
    obtain rfl := HenkinRebase.shift_unique hM ow sQ (HenkinAtomicShift.atomic_shift hM ow f sx sy hP hp')
    exact ⟨X',Y',Q,hx,hy,hp',rQ⟩)
  obtain ⟨X,Y,Q,hx,hy,hd,rQ⟩ := all B (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rq)).1
    (HenkinRebase.origin_le hM ow rq)
  obtain rfl := HenkinRebase.rebase_unique hM ow rq rQ
  exact ⟨X,Y,hx,hy,hd⟩

theorem rebase_head {member : Bool} {w a b p l r x y B q}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (lw : (V).mem l w) (rw' : (V).mem r w) (nx : NameTerm (M := M) w l b x) (ny : NameTerm (M := M) w r b y)
    (head : Atom (M := M) member w x y p) (tp : HenkinRebase.Typed (M := M) w a b p)
    (rq : HenkinRebase.Rebased hM w a b p B q) :
    ∃ X Y, NameTerm (M := M) w l B X ∧ NameTerm (M := M) w r B Y ∧ Atom (M := M) member w X Y q :=
  rebase_operands hM (leftBound := false) (rightBound := false) ow aw lw rw' nx ny head tp rq

end PPAC.Migration.HenkinAtomicRebase
