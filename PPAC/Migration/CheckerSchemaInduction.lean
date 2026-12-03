import PPAC.Migration.CheckerQuotient
import PPAC.Migration.CheckerForcingConnectives
import PPAC.Migration.Internal.FormulaCodeRecursive

namespace PPAC.Migration.CheckerSeparation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalQuotientTruth ProgramRequests CheckerProgram
open Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons
private abbrev conv := PureKuratowskiProject.convention

/-- Evaluate the actual matrix after writing the candidate into its slot
and retaining all the parameters of the separation instance. -/
def classTest (w z b n c t i C : (V).Domain) :=
  ∃ t', SetTheory.Internal.Senv_update_d I t i C t' ∧ Read (M := M) true w z b z n c t'

/-- Separation as evaluated by the original checker in the given quotient.
Both the parent and the variable being overwritten may be arbitrary. -/
def SeparationAt (w z b n Q B c E T : (V).Domain) (g : GroundData (V).Domain) :=
  ∀ f, (V).mem f E → Eventually I w f (g.params 1) → ∀ t, (V).mem t T → AssignmentReps hM g f t →
    ∀ i, (V).mem i w → ∀ A, (V).mem A Q → ∃ D, (V).mem D Q ∧ ∀ C, (V).mem C Q →
      ((V).PairMember I C D B ↔ (V).PairMember I C A B ∧ classTest hM w z b n c t i C)

private structure CutFrame (α : Type) where
  ground : GroundData α
  w : α
  z : α
  carrier : α
  relation : α
  model : α
  names : α
  classes : α

private def CutFrame.map {α β} (s : CutFrame α) (r : α → β) : CutFrame β :=
  ⟨s.ground.map r,r s.w,r s.z,r s.carrier,r s.relation,r s.model,r s.names,r s.classes⟩

private def CutFrame.up {m} (s : CutFrame (Fin m)) := s.map Fin.succ

private def classTestAt {m} (s : CutFrame (Fin m)) (b n t i C : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (SetTheory.Internal.senv_update_m (𝒞 := conv) (.bound t.succ) (.bound i.succ) (.bound C.succ) .newest)
    (ProjectSyntax.encode id (CheckerBinary.reads true s.up.w s.up.z b.succ s.up.z n.succ s.up.model 0)))

private theorem classTestAt_sat {m} (env : Env V m) (s : CutFrame (Fin m)) (b n t i C : Fin m) :
    Project.Formula.satisfies env (classTestAt s b n t i C) ↔
      classTest hM (env.bound s.w) (env.bound s.z) (env.bound b) (env.bound n) (env.bound s.model)
        (env.bound t) (env.bound i) (env.bound C) := by
  simp only [classTestAt,classTest,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    SetTheory.Internal.senv_update_sat_l I (ModelTransfer.extensionality hM),
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),read_at]
  rfl

private def memberCut {m} (s : CutFrame (Fin m)) (b n t i A : Fin m) : Project.Formula 1 m :=
  let h := s.up.up
  Project.Formula.existsMem (.bound s.carrier) (Project.Formula.forallMem (.bound s.up.carrier)
    (.iff (Project.Formula.orderedPairMem conv .newest (.bound 1) (.bound h.relation))
      (.conj (Project.Formula.orderedPairMem conv .newest (.bound A.succ.succ) (.bound h.relation))
        (classTestAt h b.succ.succ n.succ.succ t.succ.succ i.succ.succ 0))))

private def separationAtCode {m} (s : CutFrame (Fin m)) (b n : Fin m) : Project.Formula 1 m :=
  let ft := s.up.up
  let all := ft.up.up
  Project.Formula.forallMem (.bound s.names)
    (.imp (eventualAt s.up.w 0 (s.up.ground.params 1)) (Project.Formula.forallMem (.bound s.up.classes)
      (.imp (pairedAt ft.ground 1 0) (Project.Formula.forallMem (.bound ft.w)
        (Project.Formula.forallMem (.bound ft.up.carrier) (memberCut all b.succ.succ.succ.succ n.succ.succ.succ.succ 2 1 0))))))

private theorem separationAtCode_sat {m} (env : Env V m) (s : CutFrame (Fin m)) (b n : Fin m) :
    Project.Formula.satisfies env (separationAtCode s b n) ↔
      SeparationAt hM (env.bound s.w) (env.bound s.z) (env.bound b) (env.bound n) (env.bound s.carrier)
        (env.bound s.relation) (env.bound s.model) (env.bound s.names) (env.bound s.classes) (s.ground.map env.bound) := by
  simp only [separationAtCode,memberCut,SeparationAt,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_orderedPairMem_iff I,
    eventualAt_sat hM,pairedAt_sat hM,classTestAt_sat hM]
  rfl

private def badCode {m} (s : CutFrame (Fin m)) : Project.UnarySchema m :=
  {body := .existsE (.conj (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode s.up.up.w 1 0 s.up.up.z))
    (separationAtCode s.up.up 0 1).neg)
   freeClosed := by
     simp -implicitDefEqProofs [separationAtCode,memberCut,classTestAt,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]}

private theorem counterexamples {w z Q B c E T} (g : GroundData (V).Domain) :
    ∃ bad, ∀ n, (V).mem n bad ↔ (V).mem n w ∧ ∃ b, HenkinRebase.Typed (M := M) w b z n ∧
      ¬ SeparationAt hM w z b n Q B c E T g := by
  let vals : Fin 10 → (V).Domain := g.carrier ::: g.relation ::: g.filter ::: w ::: z ::: Q ::: B ::: c ::: E ::: T ::: Fin.elim0
  let env : Env V 50 := ⟨Fin.addCases (motive := fun _ => (V).Domain) g.params vals,fun _ => w⟩
  let slot (i : Fin 10) : Fin 50 := i.natAdd 40
  let s : CutFrame (Fin 50) := ⟨⟨slot 0,slot 1,slot 2,fun j => j.castAdd 10⟩,
    slot 3,slot 4,slot 5,slot 6,slot 7,slot 8,slot 9⟩
  have coords : s.map env.bound = (⟨g,w,z,Q,B,c,E,T⟩ : CutFrame _) := by
    simp only [CutFrame.map,s,env,slot,GroundData.map,Fin.addCases_left,Fin.addCases_right]
    rfl
  obtain ⟨bad,eqn⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) (badCode s) env w
  refine ⟨bad,fun n => (eqn n).trans (and_congr Iff.rfl ?_)⟩
  simp only [badCode,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinRebase.typed_at,
    Project.Formula.satisfies_neg_iff,separationAtCode_sat hM]
  change (∃ b, HenkinRebase.Typed (M := M) (s.map env.bound).w b (s.map env.bound).z n ∧
    ¬ SeparationAt hM (s.map env.bound).w (s.map env.bound).z b n (s.map env.bound).carrier (s.map env.bound).relation
      (s.map env.bound).model (s.map env.bound).names (s.map env.bound).classes (s.map env.bound).ground) ↔ _
  rw [coords]

/-- Induction in the model's own natural numbers, simultaneously in every
context width. Every child used by the step is a strict member of its parent. -/
theorem separation_induction {w z Q B c E T} {g : GroundData (V).Domain}
    (step : ∀ b n, HenkinRebase.Typed (M := M) w b z n →
      (∀ j, (V).mem j n → ∀ d, HenkinRebase.Typed (M := M) w d z j → SeparationAt hM w z d j Q B c E T g) →
      SeparationAt hM w z b n Q B c E T g) :
    ∀ b n, HenkinRebase.Typed (M := M) w b z n → SeparationAt hM w z b n Q B c E T g := by
  obtain ⟨bad,atBad⟩ := counterexamples (w := w) (z := z) (Q := Q) (B := B) (c := c) (E := E) (T := T) hM g
  intro b n ty
  apply Classical.byContradiction
  intro fails
  obtain ⟨k,hk,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))
    ⟨n,(atBad n).mpr ⟨(HenkinRebase.natural_fields hM ty).2,b,ty,fails⟩⟩
  obtain ⟨_,width,typed,noCut⟩ := (atBad k).mp hk
  apply noCut (step width k typed ?_)
  intro j small d tj
  apply Classical.byContradiction
  intro no
  exact minimal j ((atBad j).mpr ⟨(HenkinRebase.natural_fields hM tj).2,d,tj,no⟩) small

theorem negation_at {m} (v : Fin m → (V).Domain) (w x n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.singleCode 4 w x n) ↔
      CheckerQuotient.NegationHead (M := M) (v w) (v x) (v n) := by
  let r : Fin 3 → Fin m := w ::: x ::: n ::: Fin.elim0
  have move := SyntaxLogicalSyntax.singleCode_rename 4 (0 : Fin 3) 1 2 r
  change _ = SyntaxLogicalSyntax.singleCode 4 w x n at move
  rw [← move,DefinableMinimaChoice.realize_rename]
  have same : (fun j => v (r j)) = (v w ::: v x ::: v n ::: Fin.elim0) := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) j
  rw [same]
  rfl

attribute [local irreducible] SyntaxAtomSyntax.memberCode SyntaxAtomSyntax.equalCode SyntaxAtomSyntax.memberTypes
  SyntaxAtomSyntax.equalTypes HenkinAtoms.Member HenkinAtoms.Equality

private theorem member_head {m} (v : Fin m → (V).Domain) (w b f n : Fin m)
    (entry : Source.Formula.Realize (V).mem v (SyntaxAtomSyntax.membership w b f n)) :
    ∃ x y, CheckerAtomEvaluation.Head (M := M) false (v w) x y (v n) := by
  obtain ⟨s,x,y,terms,code⟩ := entry.2
  let e : Fin (m+3) → (V).Domain := Fin.lastCases y (Fin.lastCases x (Fin.lastCases s v))
  have head := (HenkinAtoms.member_at e w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc
    (Fin.last (m+1)).castSucc (Fin.last (m+2)) n.castSucc.castSucc.castSucc).mp code
  refine ⟨x,y,s,?_⟩
  simpa only [e,Fin.lastCases_last,Fin.lastCases_castSucc] using head

private theorem equality_head {m} (v : Fin m → (V).Domain) (w b f n : Fin m)
    (entry : Source.Formula.Realize (V).mem v (SyntaxAtomSyntax.equality w b f n)) :
    ∃ x y, CheckerAtomEvaluation.Head (M := M) true (v w) x y (v n) := by
  obtain ⟨x,y,terms,code⟩ := entry.2
  let e : Fin (m+2) → (V).Domain := Fin.lastCases y (Fin.lastCases x v)
  have head := (HenkinAtoms.equality_at e w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc).mp code
  refine ⟨x,y,?_⟩
  change HenkinAtoms.Equality (M := M) (v w) x y (v n)
  simpa only [e,Fin.lastCases_last,Fin.lastCases_castSucc] using head

attribute [local irreducible] SyntaxNodeSyntax.constructor SyntaxTermSyntax.term FormulaCodeSyntax.formulaCode in
set_option maxHeartbeats 1600000 in
include hM in
/-- Eliminate the original formula-code test. Its own recursive criterion
supplies smaller child codes and their exact (possibly successor) contexts. -/
theorem typed_cases {w z b n} {R : Prop} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (typed : HenkinRebase.Typed (M := M) w b z n)
    (constant : ∀ bit, HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant bit) w n → R)
    (atom : ∀ eq x y, CheckerAtomEvaluation.Head (M := M) eq w x y n → R)
    (neg : ∀ x, CheckerQuotient.NegationHead (M := M) w x n → (V).mem x n → HenkinRebase.Typed (M := M) w b z x → R)
    (binary : ∀ k x y, HenkinBinary.Head (M := M) k w x y n → (V).mem x n → (V).mem y n →
      HenkinRebase.Typed (M := M) w b z x → HenkinRebase.Typed (M := M) w b z y → R)
    (binder : ∀ all_ x d, HenkinExistential.Quantified (M := M) all_ w x n → (V).mem x n →
      (V).SuccessorOf d b → HenkinRebase.Typed (M := M) w d z x → R) : R := by
  let v : Fin 4 → (V).Domain := w ::: z ::: b ::: n ::: Fin.elim0
  have rows := SourceInterpretation.read v (Source.Derives.conjR (Source.Derives.impE
    (Source.Derives.conjL (FormulaCodeRecursive.recursive_iff (SourceInterpretation.zf hM v) 0 3 2 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))))
    (.hyp ((HenkinRebase.typed_at v 0 2 1 3).mpr typed))))
  have bin k (h : Source.Formula.Realize (V).mem v (FormulaCodeRecursiveSyntax.binaryCase k 0 2 1 3)) : R := by
    obtain ⟨_,x,y,head,smallX,smallY,tx,ty⟩ := h
    let e : Fin 6 → (V).Domain := Fin.lastCases y (Fin.lastCases x v)
    exact binary k x y ((HenkinBinary.head_at e k 0 4 5 3).mp head) smallX smallY
      ((HenkinRebase.typed_at e 0 2 1 4).mp tx) ((HenkinRebase.typed_at e 0 2 1 5).mp ty)
  have quant all_ (h : Source.Formula.Realize (V).mem v
      (FormulaCodeRecursiveSyntax.singleCase (SyntaxLogicalSyntax.quantifierTag all_) true 0 2 1 3)) : R := by
    obtain ⟨_,x,head,small,d,succ,tx⟩ := h
    let e : Fin 5 → (V).Domain := Fin.lastCases x v
    let u : Fin 6 → (V).Domain := Fin.lastCases d e
    exact binder all_ x d ((HenkinExistential.quantified_at e all_ 0 4 3).mp head) small
      ((HenkinRebase.succ_at hM u 5 2).mp succ) ((HenkinRebase.typed_at u 0 5 1 4).mp tx)
  rcases rows with h | h | h | h | h | h | h | h
  · rcases h with (h | h) | (h | h)
    · apply constant false
      apply (HenkinAxioms.quote_at v (CheckerForcingConnectives.constant false) 0 3).mp
      exact SourceInterpretation.read v (OriginalQuotationNodeFields.tree_of_constructor 0 [] 0 3 Fin.elim0 (.eqRefl 0) (.hyp h.2))
    · apply constant true
      apply (HenkinAxioms.quote_at v (CheckerForcingConnectives.constant true) 0 3).mp
      exact SourceInterpretation.read v (OriginalQuotationNodeFields.tree_of_constructor 1 [] 0 3 Fin.elim0 (.eqRefl 0) (.hyp h.2))
    · obtain ⟨x,y,head⟩ := member_head v 0 2 1 3 h
      exact atom false x y head
    · obtain ⟨x,y,head⟩ := equality_head v 0 2 1 3 h
      exact atom true x y head
  · obtain ⟨_,x,head,small,tx⟩ := h
    let e : Fin 5 → (V).Domain := Fin.lastCases x v
    exact neg x ((negation_at e 0 4 3).mp head) small ((HenkinRebase.typed_at e 0 2 1 4).mp tx)
  · exact bin 0 h
  · exact bin 1 h
  · exact bin 2 h
  · exact bin 3 h
  · exact quant true h
  · exact quant false h

/-- At a binder the induction hypothesis ranges over every eligible
assignment, parent and overwritten slot at the successor width. -/
def QuantifierCuts (w z Q B c E T : (V).Domain) (g : GroundData (V).Domain) :=
  ∀ b n, HenkinRebase.Typed (M := M) w b z n → ∀ all_ x d,
    HenkinExistential.Quantified (M := M) all_ w x n → (V).SuccessorOf d b → HenkinRebase.Typed (M := M) w d z x →
    SeparationAt hM w z d x Q B c E T g → SeparationAt hM w z b n Q B c E T g

/-- The only schema step requiring a new name is the quantified one.
Boolean closure and the two atomic kinds use the actual separated subsets.
The induction also applies to formula codes of nonstandard depth. -/
theorem separation_by_heads {w z Q B c E T} {g : GroundData (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem w)
    (constant : ∀ b n, HenkinRebase.Typed (M := M) w b z n → ∀ bit,
      HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant bit) w n → SeparationAt hM w z b n Q B c E T g)
    (atom : ∀ b n, HenkinRebase.Typed (M := M) w b z n → ∀ eq x y,
      CheckerAtomEvaluation.Head (M := M) eq w x y n → SeparationAt hM w z b n Q B c E T g)
    (neg : ∀ b n, HenkinRebase.Typed (M := M) w b z n → ∀ x, CheckerQuotient.NegationHead (M := M) w x n →
      SeparationAt hM w z b x Q B c E T g → SeparationAt hM w z b n Q B c E T g)
    (bin : ∀ b n, HenkinRebase.Typed (M := M) w b z n → ∀ k x y, HenkinBinary.Head (M := M) k w x y n →
      SeparationAt hM w z b x Q B c E T g → SeparationAt hM w z b y Q B c E T g → SeparationAt hM w z b n Q B c E T g)
    (quant : QuantifierCuts hM w z Q B c E T g) :
    ∀ b n, HenkinRebase.Typed (M := M) w b z n → SeparationAt hM w z b n Q B c E T g := by
  apply separation_induction hM
  intro b n ty ih
  exact typed_cases hM ow ty (constant b n ty) (atom b n ty)
    (fun x head small tx => neg b n ty x head (ih x small b tx))
    (fun k x y head sx sy tx ty' => bin b n ty k x y head (ih x sx b tx) (ih y sy b ty'))
    (fun all_ x d head sx sd tx => quant b n ty all_ x d head sd tx (ih x sx d tx))

end PPAC.Migration.CheckerSeparation
