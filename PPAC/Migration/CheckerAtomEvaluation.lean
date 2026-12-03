import PPAC.Migration.CheckerBinary
import PPAC.Migration.HenkinAtoms

namespace PPAC.Migration.CheckerAtomEvaluation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms ForcingSeparationTrace
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- The de Bruijn index in the native term and the corresponding position
in the program's assignment run in opposite directions. -/
def Position (w limit term pos : (V).Domain) : Prop :=
  (V).mem pos w ∧ ∃ j d, VariableCode (M := M) true w j term ∧ (V).SuccessorOf d j ∧
    (V).mem d w ∧ HenkinIndex.Sum (M := M) w pos d limit

include hM
theorem position_at {m} (v : Fin m → (V).Domain) (w b f limit term j d p : Fin m)
    (row : Source.Formula.Realize (V).mem v (boundReadAt w b f limit term j d p)) :
    Position (M := M) (v w) (v limit) (v term) (v p) := by
  exact ⟨row.2.2.2.2.1,v j,v d,(variable_at v true w j term).mp row.1,
    (HenkinRebase.succ_at hM v d j).mp row.2.2.2.1,row.2.2.1,
    (HenkinIndex.sum_at v w p d limit).mp row.2.2.2.2.2.2.2⟩

theorem position_unique {w lim t p q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : Position (M := M) w lim t p) (right : Position (M := M) w lim t q) : p = q := by
  obtain ⟨pw,j,d,one,sd,dw,sum⟩ := left
  obtain ⟨qw,k,e,two,se,_,sum'⟩ := right
  let v : Fin 4 → (V).Domain := w ::: j ::: k ::: t ::: Fin.elim0
  have jk : j = k := SourceInterpretation.read v (SyntaxVariableDecode.index_eq (SourceInterpretation.zf hM v) true 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((variable_at v true 0 1 3).mpr one))
    (.hyp ((variable_at v true 0 2 3).mpr two)))
  subst k
  have de := (ModelTransfer.extensionality hM).eq_of_same_members d e (fun x => (sd x).trans (se x).symm)
  subst e
  let a : Fin 5 → (V).Domain := w ::: p ::: q ::: d ::: lim ::: Fin.elim0
  let zf := SourceInterpretation.zf hM a
  exact SourceInterpretation.read a (NaturalAdditionCancellation.cancel_right (ZFContext.arithmetic zf) 0 1 2 3 4
    (ZFContext.recAdd zf) (ZFContext.separation zf NaturalAdditionCancellation.matrix)
    (.hyp ((ConstructibleParameters.omega_at _ a 0).mpr ow)) (.hyp pw) (.hyp qw) (.hyp dw)
    (.hyp ((HenkinIndex.sum_at a 0 1 3 4).mpr sum)) (.hyp ((HenkinIndex.sum_at a 0 2 3 4).mpr sum')))

/-- Evaluate an atomic instruction on the relation of the coded quotient. -/
theorem at_instruction (equality : Bool) {w a n rows root op i j c Q B f x y}
    (code : SetTheory.Internal.Sformula_d I w a n rows root) (edge : (V).PairMember I root op rows)
    (operation : SetTheory.Internal.Sop_d I (if equality then 1 else 0) op i j)
    (model : SetTheory.Internal.Smdl_d I c Q B) (assigned : (V).IsSetFunctionFromTo I f w Q)
    (left : (V).PairMember I i x f) (right : (V).PairMember I j y f) :
    SetTheory.Internal.Satisfies_d I w c a f ↔ (if equality then x = y else (V).PairMember I x y B) := by
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨E,space,_⟩ := SetTheory.Internal.senv_space_l I zf w model.2.1
  obtain ⟨H,table⟩ := SetTheory.Internal.seval_exists_l I zf Q B E rows code.2.1.2.1.1
  refine (SetTheory.Internal.satisfies_decode_l I zf.1 model code space).trans ?_
  cases equality
  · exact SetTheory.Internal.ssat_rel_l I zf code.2.1 table edge operation space ((space f).mpr assigned) left right
  · exact SetTheory.Internal.ssat_eq_l I zf code.2.1 table edge operation space ((space f).mpr assigned) left right

def Head (equality : Bool) (w x y root : (V).Domain) : Prop :=
  if equality then Equality (M := M) w x y root else ∃ s, Member (M := M) w s x y root

theorem fields {w x y u v n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (eq : Bool) (h : Head (M := M) eq w x y n) (h' : Head (M := M) eq w u v n) : x = u ∧ y = v := by
  cases eq with
  | true =>
    let a : Fin 6 → (V).Domain := w ::: x ::: y ::: u ::: v ::: n ::: Fin.elim0
    exact SourceInterpretation.read a (SyntaxAtomUnique.equal_fields (SourceInterpretation.zf hM a) 0 1 2 3 4 5
      (.hyp ((ConstructibleParameters.omega_at _ a 0).mpr ow)) (.hyp ((equality_at a 0 1 2 5).mpr h))
      (.hyp ((equality_at a 0 3 4 5).mpr h')))
  | false =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨r,hr⟩ := h'
    let a : Fin 8 → (V).Domain := w ::: s ::: x ::: y ::: r ::: u ::: v ::: n ::: Fin.elim0
    exact SourceInterpretation.read a (.conjR (SyntaxAtomUnique.member_fields (SourceInterpretation.zf hM a) 0 1 2 3 4 5 6 7
      (.hyp ((ConstructibleParameters.omega_at _ a 0).mpr ow)) (.hyp ((member_at a 0 1 2 3 7).mpr hs))
      (.hyp ((member_at a 0 4 5 6 7).mpr hr))))

def Run (eq : Bool) (w b f root a : (V).Domain) : Prop :=
  ∃ lim x y i j n rows k op,
    HenkinIndex.Sum (M := M) w f b lim ∧ Head (M := M) eq w x y root ∧
    Position (M := M) w lim x i ∧ Position (M := M) w lim y j ∧
    SetTheory.Internal.Sformula_d I w a n rows k ∧ (V).PairMember I k op rows ∧
    SetTheory.Internal.Sop_d I (if eq then 1 else 0) op i j

/-- A known variable layout fixes the value of every checked atomic program
at that native root. This also applies after an enclosing binder updated the
assignment, including the two members of an expanded subset atom. -/
theorem at_positions {w b free root a c Q B t lim x y i j X Y} (eq : Bool)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (run : Run hM eq w b free root a) (sum : HenkinIndex.Sum (M := M) w free b lim)
    (hd : Head (M := M) eq w x y root) (px : Position (M := M) w lim x i) (py : Position (M := M) w lim y j)
    (model : SetTheory.Internal.Smdl_d I c Q B) (assignment : (V).IsSetFunctionFromTo I t w Q)
    (ix : (V).PairMember I i X t) (jy : (V).PairMember I j Y t) :
    SetTheory.Internal.Satisfies_d I w c a t ↔ (if eq then X = Y else (V).PairMember I X Y B) := by
  obtain ⟨L,u,v,i',j',n,F,k,op,sl,hd',px',py',code,row,ins⟩ := run
  let e : Fin 5 → (V).Domain := w ::: free ::: b ::: lim ::: L ::: Fin.elim0
  have same : lim = L := SourceInterpretation.read e (ZFArithmetic.add_unique (SourceInterpretation.zf hM e)
    0 1 2 3 4 (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) (.hyp bw)
    (.hyp ((HenkinIndex.sum_at e 0 1 2 3).mpr sum)) (.hyp ((HenkinIndex.sum_at e 0 1 2 4).mpr sl)))
  obtain rfl := same
  obtain ⟨rfl,rfl⟩ := fields hM ow eq hd hd'
  obtain rfl := position_unique hM ow px px'
  obtain rfl := position_unique hM ow py py'
  exact at_instruction hM eq code row ins model assignment ix jy

theorem compare {w b free root a a' c Q B t} (eq : Bool)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (one : Run hM eq w b free root a) (two : Run hM eq w b free root a')
    (model : SetTheory.Internal.Smdl_d I c Q B) (assignment : (V).IsSetFunctionFromTo I t w Q) :
    SetTheory.Internal.Satisfies_d I w c a t ↔ SetTheory.Internal.Satisfies_d I w c a' t := by
  obtain ⟨lim,x,y,i,j,n,F,k,op,sum,hd,px,py,code,row,ins⟩ := one
  obtain ⟨X,_,ix⟩ := assignment.2.2 i px.1
  obtain ⟨Y,_,jy⟩ := assignment.2.2 j py.1
  exact (at_instruction hM eq code row ins model assignment ix jy).trans
    (at_positions hM eq ow bw two sum hd px py model assignment ix jy).symm

omit hM in
private theorem compiled_head {m} (v : Fin m → (V).Domain) (eq : Bool) (w b z x y raw n : Fin m)
    (atom : Source.Formula.Realize (V).mem v (ProjectAtomicSyntax.compiled (if eq then 1 else 0) w b z x y raw n)) :
    Head (M := M) eq (v w) (v x) (v y) (v n) := by
  cases eq with
  | true => exact (equality_at v w x y n).mp atom.2
  | false =>
    have input : Source.Formula.Realize (V).mem v (ProjectAtomicSyntax.memberResult w x y n) := atom.2
    obtain ⟨sym,_,hd⟩ := input
    let e := Fin.lastCases (motive := fun _ => (V).Domain) sym v
    have out := (member_at e w.castSucc (Fin.last m) x.castSucc y.castSucc n.castSucc).mp hd
    exact ⟨sym,by simpa only [e,Fin.lastCases_last,Fin.lastCases_castSucc] using out⟩

theorem of_row {m} (v : Fin m → (V).Domain) (eq : Bool) (node : Fin 6 → Fin m)
    (p : Fin 4 → Fin m) (s : Fin 10 → Fin m)
    (typed : Source.Formula.Realize (V).mem v (programCode.rename (codeSlots (node 0) (p 0) (p 1) (p 2) (p 3))))
    (row : Source.Formula.Realize (V).mem v (atomDonorRow eq node p s)) :
    Run hM eq (v (node 0)) (v (node 3)) (v (node 4)) (v (node 5)) (v (p 0)) := by
  rw [DefinableMinimaChoice.realize_rename,codeSlots_comp] at typed
  have instruction := row.2.2.2.2
  rw [DefinableMinimaChoice.realize_rename,codeSlots_comp] at instruction
  have op := (instruction_realizes hM _ _ _ _ _ _).mp instruction
  refine ⟨v (s 0),v (s 1),v (s 2),v (s 5),v (s 8),v (p 1),v (p 2),v (p 3),v (s 9),
    (HenkinIndex.sum_at v _ _ _ _).mp row.1,?_,position_at hM v _ _ _ _ _ _ _ _ row.2.2.1,
    position_at hM v _ _ _ _ _ _ _ _ row.2.2.2.1,(program_code_realizes hM ..).mp typed,op⟩
  exact compiled_head v eq (node 0) (node 3) (node 1) (s 1) (s 2) (node 2) (node 5) row.2.1

end PPAC.Migration.CheckerAtomEvaluation
