import PPAC.Migration.InternalQuotientTruth
import PPAC.Migration.ForcingSeparationTrace
import PPAC.Migration.InternalConsistency
import PPAC.Migration.ProjectCompilerQuotation
import PPAC.Migration.Internal.OriginalQuotationNodeFields

namespace PPAC.Migration.CheckerModel
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace
open SyntaxRenameQuerySyntax (of_eq)
open HornBinderSyntax (existsMany old slot)
set_option maxRecDepth 16384

private def packed {m} (p q : Formula (m+5)) := existsMany 5 (p.conj q)

private def registered {m} (w z b free root : Fin m) : Formula (m+5) :=
  bodyDonorAt compiledDonorHistoryEvidence
    (bodyTraceSlots (old 5 w) (old 5 z) (slot 5 0) (old 5 b) (old 5 free) (old 5 root))
    (fun j : Fin 4 => slot 5 j.succ)

/-- Read a checked translation of the original formula code on this assignment. -/
def readAt {m} (w z b free root c f : Fin m) : Formula m :=
  packed (registered w z b free root) (assignmentRootTruth (old 5 w) (old 5 c) (slot 5 1) (old 5 f))

theorem false_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b free root U R c f : Fin m)
    (hw : Derives Γ (omega w))
    (quote : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root))
    (assignment : Derives Γ (existsEvaluationInputAt w U R c f))
    (read : Derives Γ (readAt w z b free root c f)) : Derives Γ .bot := by
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 List.nil w root Fin.elim0 hw (.eqRefl w) quote
  refine NativeProofQuotation.eliminate_objects zf 5
    (fun r v => let node := bodyTraceSlots (r w) (r z) (v 0) (r b) (r free) (r root)
                let output := fun j : Fin 4 => v j.succ
                (bodyDonorAt compiledDonorHistoryEvidence node output).conj
                  (assignmentRootTruth (r w) (r c) (output 0) (r f))) read .bot ?_
  intro l Δ r v zf₁ move row
  let node := bodyTraceSlots (r w) (r z) (v 0) (r b) (r free) (r root)
  let output := fun j : Fin 4 => v j.succ
  have truth : Derives Δ (assignmentRootTruth (r w) (r c) (output 0) (r f)) := .conjR row
  have omega₁ := of_eq (omega_rename w r) (move hw)
  have head₁ := of_eq (SyntaxNodeSyntax.constructor_rename 0 0 w Fin.elim0 root r) (move head)
  have assigned := of_eq (existsEvaluationInputAt_rename w U R c f r) (move assignment)
  refine with_compiled_donor_history_evidence zf₁ node output (.conjL row) .bot ?_
  intro k Ξ s H zf₂ lift checked present
  have omega₂ := of_eq (omega_rename (r w) s) (lift omega₁)
  have shape : Derives Ξ (SyntaxNodeSyntax.constructor 0 0 (s (r w)) Fin.elim0 (s (r root))) := by
    have none : (fun i : Fin 0 => s (r i.elim0)) = (Fin.elim0 : Fin 0 → Fin k) := funext (fun i => i.elim0)
    simpa only [SyntaxNodeSyntax.constructor_rename, none] using lift head₁
  have eqv := falsum_evaluation_from_history zf₂ H (s (r U)) (s (r R)) (s (r c)) (s (r f))
    (s ∘ node) (s ∘ output) omega₂ shape checked present
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ s) (lift assigned))
  exact .impE (.conjL eqv) (of_eq (assignmentRootTruth_rename _ _ _ _ s) (lift truth))

def falseLaw {m} (w z b free root U R c f : Fin m) : Sentence :=
  ((omega w).imp ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root).imp
    ((existsEvaluationInputAt w U R c f).imp (readAt w z b free root c f).neg))).close

theorem false_kernel {m} (w z b free root U R c f : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (falseLaw w z b free root U R c f)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  exact false_read (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) _) _) _) _)
    w z b free root U R c f
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inr (Or.inr (Or.inl rfl))))
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

open YesMetaZFC.SetTheory.Definitional.Project (fo_formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC

/-- Every fixed closed source sentence has a genuine checked program at its quoted
native code. The ambient natural numbers and the candidate code are internal. -/
theorem quoted_program {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (input : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 0) (hc : input.FreeClosed)
    (w z root : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hq : Derives Γ (PureQuotationSyntax.formula (fo_formula input hc) w root)) :
    Derives Γ (filterDonorProgram w z z root) := by
  apply compiled_filter_donor_program zf w z z root hw hz
  let tree := ProjectEncode.formula input
  let B := (Formula.mem (Fin.last m) w.castSucc).conj (OriginalTreeQuotationSyntax.tree tree w.castSucc (Fin.last m))
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) (OriginalTreeQuotationExistence.tree_exists zf tree w hw)
  have row : Derives Δ B := .hyp (Or.inl rfl)
  have zf₁ := ZFContext.under zf B
  have ow := of_eq (omega_rename w Fin.castSucc) (under hw B)
  have ez := of_eq (empty_rename z Fin.castSucc) (under hz B)
  have quote := of_eq (PureQuotationSyntax.formula_rename _ w root Fin.castSucc) (under hq B)
  have run := ProjectCompilerQuotation.construct zf₁ input hc w.castSucc z.castSucc z.castSucc
    (Fin.last m) root.castSucc ow ez ez (.conjR row) quote
  have nat := OmegaStructureAlgebra.zero_member w.castSucc z.castSucc (ZFContext.arithmetic zf₁).base.extensionality ow ez
  have typed := ProjectCompilerSourceValid.valid_input zf₁ w.castSucc (Fin.last m) z.castSucc root.castSucc z.castSucc ow nat run
  apply Derives.exI (Fin.last m)
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, id_eq, ProjectSourceCodeSyntax.sourceCode_rename,
    ProjectCompilerCodeSyntax.compiled_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) (.conjI typed run)

def falseProgramLaw {m} (w z root U R c f : Fin m) : Sentence :=
  ((omega w).imp ((empty z).imp ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root).imp
    ((existsEvaluationInputAt w U R c f).imp ((filterDonorProgram w z z root).conj (readAt w z z z root c f).neg))))).close

/-- At the exact native root both a checked realization exists and every attempted
true reading is rejected, for the given model and assignment. -/
theorem false_program_kernel {m} (w z root U R c f : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (falseProgramLaw w z root U R c f)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  let zf := ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) (omega w)) (empty z))
    (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root)) (existsEvaluationInputAt w U R c f)
  apply Derives.conjI
  · exact quoted_program zf .falsum (by simp -implicitDefEqProofs [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]) w z root
      (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inr (Or.inr (Or.inl rfl))))
      (by simpa -implicitDefEqProofs only [fo_formula] using (show Derives _ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root) from .hyp (Or.inr (Or.inl rfl))))
  · apply Derives.impI
    exact false_read (ZFContext.add zf _) w z z z root U R c f
      (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (.hyp (Or.inr (Or.inr (Or.inl rfl))))
      (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

section Quotient
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
open SymmetricQuotient InternalForcingTable InternalQuotientTruth ProgramRequests
variable {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct N
local notation "I" => KuratowskiZF.interpretation hN

private def extended {A : Type} {m} (v : Fin m → A) (raw a len F i : A) : Fin (m+5) → A :=
  Fin.lastCases i (Fin.lastCases F (Fin.lastCases len (Fin.lastCases a (Fin.lastCases raw v))))

private theorem packed_realizes {A : Type} {m} (e : A → A → Prop) (v : Fin m → A) (p q : Formula (m+5)) :
    Formula.Realize e v (packed p q) ↔
      ∃ raw a len F i, Formula.Realize e (extended v raw a len F i) p ∧ Formula.Realize e (extended v raw a len F i) q :=
  Iff.rfl

private theorem program_of_registered {A : Type} {m} (e : A → A → Prop) (v : Fin (m+5) → A)
    (w z b free root : Fin m) (row : Formula.Realize e v (registered w z b free root)) :
    Formula.Realize e (v ∘ codeSlots (old 5 w) (slot 5 1) (slot 5 2) (slot 5 3) (slot 5 4)) programCode :=
  (DefinableMinimaChoice.realize_rename e programCode _ v).mp row.1

private theorem forcing_at_program (g : GroundData (V).Domain) (w c P R E pairs T f t a len F i : (V).Domain)
    (codes : AllCodes hN g w P R E pairs c T) (typed : SetTheory.Internal.Sformula_d I w a len F i)
    (hf : (V).mem f E) (tail : Eventually I w f (g.params 1))
    (ht : (V).mem t T) (reps : AssignmentReps hN g f t) :
    SetTheory.Internal.Satisfies_d I w c a t ↔ ∃ H, History hN g P R F pairs len H ∧
      ∃ p, (V).mem p g.filter ∧ ForcesRow hN H i f p := by
  obtain ⟨H,hH,unique,atRow⟩ := codes a len F i typed
  have truth := atRow f hf tail t ht reps
  constructor
  · exact fun h => ⟨H,hH,truth.mp h⟩
  · rintro ⟨K,hK,p,hp,forced⟩
    have eqn := unique K hK
    exact truth.mpr ⟨p,hp,Eq.mp (congrArg (fun table => ForcesRow hN table i f p) eqn) forced⟩

private theorem same_predicate {A : Type} (P : A → A → A → A → Prop) {x y z t x' y' z' t' : A}
    (ex : x = x') (ey : y = y') (ez : z = z') (et : t = t') : P x y z t ↔ P x' y' z' t' := by
  cases ex; cases ey; cases ez; cases et; rfl


/-- Read the checker's numeric conclusion using the forcing table of the same
quotient. All compiler fields, row indices and forcing witnesses are internal. -/
theorem read_iff_forced {m} (v : Fin m → N.Carrier .set) (w z b free root c t : Fin m)
    (g : GroundData (V).Domain) (P R E pairs T f : (V).Domain)
    (codes : AllCodes hN g (v w) P R E pairs (v c) T)
    (hf : (V).mem f E) (tail : Eventually I (v w) f (g.params 1))
    (ht : (V).mem (v t) T) (reps : AssignmentReps hN g f (v t)) :
    Formula.Realize (V).mem v (readAt w z b free root c t) ↔
      ∃ raw a len F i, Formula.Realize (V).mem (extended v raw a len F i) (registered w z b free root) ∧
        ∃ H, History hN g P R F pairs len H ∧ ∃ p, (V).mem p g.filter ∧ ForcesRow hN H i f p := by
  rw [readAt,packed_realizes]
  refine exists_congr (fun raw => exists_congr (fun a => exists_congr (fun len => exists_congr (fun F => exists_congr (fun i => ?_)))))
  let env := extended v raw a len F i
  apply and_congr_right
  intro row
  have prog := program_of_registered (V).mem env w z b free root row
  have atOld (j : Fin m) : env (old 5 j) = v j := by simp only [env,extended,old,Fin.lastCases_castSucc]
  have atA : env (slot 5 1) = a := by
    change env (Fin.last (m+1)).castSucc.castSucc.castSucc = a
    simp only [env,extended,Fin.lastCases_castSucc,Fin.lastCases_last]
  have atLen : env (slot 5 2) = len := by
    change env (Fin.last (m+2)).castSucc.castSucc = len
    simp only [env,extended,Fin.lastCases_castSucc,Fin.lastCases_last]
  have atF : env (slot 5 3) = F := by
    change env (Fin.last (m+3)).castSucc = F
    simp only [env,extended,Fin.lastCases_castSucc,Fin.lastCases_last]
  have atI : env (slot 5 4) = i := by
    change env (Fin.last (m+4)) = i
    simp only [env,extended,Fin.lastCases_last]
  have coords : env ∘ codeSlots (old 5 w) (slot 5 1) (slot 5 2) (slot 5 3) (slot 5 4) = codeSlots (v w) a len F i := by
    rw [show env ∘ codeSlots (old 5 w) (slot 5 1) (slot 5 2) (slot 5 3) (slot 5 4) = _ from codeSlots_comp env _ _ _ _ _]
    rw [atOld,atA,atLen,atF,atI]
  have record : Formula.Realize (V).mem (codeSlots (v w) a len F i) programCode :=
    Eq.mp (congrArg (fun valuation => Formula.Realize (V).mem valuation programCode) coords) prog
  have typed := (program_code_realizes hN (v w) a len F i).mp record
  have evaluated := assignment_root_truth_realizes hN (old 5 w) (old 5 c) (slot 5 1) (old 5 t) env
  exact evaluated.trans ((same_predicate (SetTheory.Internal.Satisfies_d I) (atOld w) (atOld c) atA (atOld t)).trans
    (forcing_at_program hN g (v w) (v c) P R E pairs T f (v t) a len F i codes typed hf tail ht reps))

end Quotient

end PPAC.Migration.CheckerModel
