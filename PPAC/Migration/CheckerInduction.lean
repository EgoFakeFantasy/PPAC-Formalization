import PPAC.Migration.CheckerBinder
import PPAC.Migration.CheckerConstant
import PPAC.Migration.CheckerAtomReading
import PPAC.Migration.CheckerUniversalTruth
import PPAC.Migration.ForcingOpenCode
import PPAC.Migration.SetInduction

namespace PPAC.Migration.CheckerInduction
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace CheckerBinary CheckerBinder
open SyntaxRenameQuerySyntax (of_eq)
open HornBinderSyntax (old slot existsMany existsMany_rename lift_old lift_slot assign_old assign_slot)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 16384
set_option autoImplicit false

private theorem assignments_move {m l} (w z d f x U R c : Fin m) (r : Fin m → Fin l) :
    (allAssignments w z d f x U R c).rename r = allAssignments (r w) (r z) (r d) (r f) (r x) (r U) (r R) (r c) := by
  simp only [allAssignments,Formula.rename,existsEvaluationInputAt_rename,coherent_rename,Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc]

/-- A single original code works at every internal bound depth and free scope
and every valid assignment in the fixed set model. Params are omega, zero,
carrier, membership relation and the model code. -/
def good {m : Nat} (v : Fin 5 → Fin m) (x : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 2 (((Formula.mem (slot 2 0) (old 2 (v 0))).imp
    ((Formula.mem (slot 2 1) (old 2 (v 0))).imp
      (allAssignments (old 2 (v 0)) (old 2 (v 1)) (slot 2 0) (slot 2 1)
        (old 2 x) (old 2 (v 2)) (old 2 (v 3)) (old 2 (v 4))))))

theorem good_rename {m l} (v : Fin 5 → Fin m) (x : Fin m) (r : Fin m → Fin l) :
    (good v x).rename r = good (r ∘ v) (r x) := by
  simp only [good,OriginalUniversalBlock.allMany_rename,Formula.rename,assignments_move,lift_old,lift_slot,Function.comp_apply]

private theorem specialize {m} {Γ : Context m} (v : Fin 5 → Fin m) (x b f : Fin m)
    (h : Derives Γ (good v x)) (hb : Derives Γ (.mem b (v 0))) (hf : Derives Γ (.mem f (v 0))) :
    Derives Γ (allAssignments (v 0) (v 1) b f x (v 2) (v 3) (v 4)) := by
  let vals : Fin 2 → Fin m := SetLanguage.args2 b f
  have p := OriginalUniversalBlock.at_many 2 _ vals h
  simp only [Formula.rename,assign_old,assign_slot,assignments_move] at p
  exact .impE (.impE p hb) hf

private theorem at_graph {m} {Γ : Context m} (v : Fin 5 → Fin m) (x b f t : Fin m)
    (h : Derives Γ (allAssignments (v 0) (v 1) b f x (v 2) (v 3) (v 4)))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ (coherent (v 0) (v 1) b f x (v 4) t) := by
  exact .impE (of_eq (by simp only [Formula.instantiate,Formula.rename,existsEvaluationInputAt_rename,coherent_rename,
    Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]) (Derives.allE t h)) model

private theorem establish {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x : Fin m)
    (point : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b f t : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → Derives Δ (.mem b (r (v 0))) → Derives Δ (.mem f (r (v 0))) →
      Derives Δ (existsEvaluationInputAt (r (v 0)) (r (v 2)) (r (v 3)) (r (v 4)) t) →
      Derives Δ (coherent (r (v 0)) (r (v 1)) b f (r x) (r (v 4)) t)) : Derives Γ (good v x) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  apply Derives.impI
  apply Derives.allI
  apply Derives.impI
  let r : Fin m → Fin (m+3) := old 3
  let B := Formula.mem (slot 2 0) (old 2 (v 0))
  let F := Formula.mem (slot 2 1) (old 2 (v 0))
  let M := existsEvaluationInputAt (r (v 0)) (r (v 2)) (r (v 3)) (r (v 4)) (Fin.last (m+2))
  let Γ₂ := HornBinderSyntax.raisedContext 2 Γ
  let Ξ := Context.add F (Context.add B Γ₂)
  let Δ := Context.add M (Context.image Formula.raise Ξ)
  let zf' : ZFContext.Evidence Δ := ZFContext.under (ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2 zf) B) F) M
  have keep {P : Formula m} (hp : Derives Γ P) : Derives Δ (P.rename r) := by
    have h : Derives Γ₂ (P.raise.raise) := .rename Fin.castSucc (.rename Fin.castSucc hp)
    exact of_eq (by simp only [Formula.raise,rename_comp]; rfl) (under (add (add h B) F) M)
  exact point r (slot (m := m) 2 0).castSucc (slot (m := m) 2 1).castSucc (Fin.last (m+2)) zf' keep
    (under (.hyp (Or.inr (Or.inl rfl)) : Derives Ξ B) M) (under (.hyp (Or.inl rfl) : Derives Ξ F) M) (.hyp (Or.inl rfl))

theorem good_binary {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (kind : Fin 4) (x y root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind (v 0) x y root))
    (a : Derives Γ (good v x)) (b : Derives Γ (good v y)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move hd hf model
  have get (u : Fin m) (h : Derives Γ (good v u)) := at_graph (r ∘ v) (r u) d f t
    (specialize (r ∘ v) (r u) d f (of_eq (good_rename v u r) (move h)) hd hf) model
  exact binary_coherent zf₁ kind _ _ d f (r x) (r y) (r root) _ _ _ t (of_eq (omega_rename _ r) (move hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move head)) model (get x a) (get y b)

theorem good_exists {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 (v 0) x root))
    (body : Derives Γ (good v x)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move hd hf model
  let w := r (v 0)
  have ow := of_eq (omega_rename _ r) (move hw)
  have next := Derives.impE (step_at w d (.conjL ow)) hd
  let out := coherent w (r (v 1)) d f (r root) (r (v 4)) t
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s u => (Formula.mem (u 0) (s w)).conj (successor (u 0) (s d))) next out ?_
  intro k Ξ s D zf₂ lift step
  have nat := of_eq (omega_rename _ s) (lift ow)
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun h i => (Formula.mem (i 0) (h (s w))).conj
    (NaturalAdditionSyntax.sum (h (s w)) (h (s f)) (h (s d)) (i 0)))
    (ZFArithmetic.add_exists zf₂ (s w) (s f) (s d) nat (lift hf) (lift hd)) (out.rename s) ?_
  intro n Θ h index zf₃ stepUp sum
  let e := h ∘ s ∘ r
  have carry {P : Formula m} (proof : Derives Γ P) : Derives Θ (P.rename e) :=
    of_eq (by simp only [rename_comp,e]; rfl) (stepUp (lift (move proof)))
  have goodBody := of_eq (good_rename v x e) (carry body)
  have subs := specialize (e ∘ v) (e x) (h (D 0)) (h (s f)) goodBody (stepUp (.conjL step)) (stepUp (lift hf))
  have actual := of_eq (existsEvaluationInputAt_rename _ _ _ _ _ (h ∘ s)) (of_eq (rename_comp _ s h) (stepUp (lift model)))
  have result := existential_coherent zf₃ _ _ (h (s d)) (h (D 0)) (h (s f)) (index 0) (e x) (e root) _ _ _ (h (s t))
    (of_eq (omega_rename _ e) (carry hw)) (stepUp (lift hd)) (stepUp (lift hf))
    (of_eq (successor_rename _ _ h) (stepUp (.conjR step))) (.conjR sum)
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e) (carry head)) actual subs
  exact of_eq (by simp only [out,coherent_rename,e,w,Function.comp_apply]) result

theorem good_forall {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x root : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 9 (v 0) x root))
    (body : Derives Γ (good v x)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move hd hf model
  let w := r (v 0)
  have ow := of_eq (omega_rename _ r) (move hw)
  have next := Derives.impE (step_at w d (.conjL ow)) hd
  let out := coherent w (r (v 1)) d f (r root) (r (v 4)) t
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s u => (Formula.mem (u 0) (s w)).conj (successor (u 0) (s d))) next out ?_
  intro k Ξ s D zf₂ lift step
  let e := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Ξ (P.rename e) := of_eq (rename_comp P r s) (lift (move h))
  have subs := specialize (e ∘ v) (e x) (D 0) (s f) (of_eq (good_rename v x e) (carry body)) (.conjL step) (lift hf)
  have result := CheckerUniversalTruth.universal_coherent zf₂ _ _ (s d) (D 0) (s f) (e root) (e x) _ _ _ (s t)
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz)) (lift hd) (lift hf) (.conjR step)
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e) (carry head))
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ s) (lift model)) subs
  exact of_eq (by simp only [out,coherent_rename,e,w,Function.comp_apply]) result

/-- The original native tag for negation is shared by both derivations. Retain
both the raw and native child identifiers when opening the recorded instruction. -/
theorem negation_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bit : Bool)
    (w z b free x root U R c t : Fin m) (hw : Derives Γ (omega w))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x root))
    (valid : Derives Γ (existsEvaluationInputAt w U R c t))
    (cx : Derives Γ (coherent w z b free x c t)) (hit : Derives Γ (reads bit w z b free root c t)) :
    Derives Γ (signed bit (reads true w z b free x c t).neg) := by
  let goal := signed bit (reads true w z b free x c t).neg
  refine with_read zf bit w z b free root c t hit goal ?_
  intro l Δ r H zf₁ p same move checked value
  have top := HornExprConstructor.output_subst 1 4 (r w) (r root) p.compiled (fun _ => r x) same
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move head))
  have link := negation_donor_history_at_program zf₁ H p.node p.output (r x) (of_eq (omega_rename _ r) (move hw)) top checked p.present
  refine NativeProofQuotation.eliminate_objects zf₁ 7 (fun s fields =>
    let prog : Fin 4 → _ := fun j => fields ((j.castAdd 1).natAdd 2)
    (negationDonorRow (.equal 0 0) (s ∘ p.node) (fields 0) (fields 1) prog (s ∘ p.output) (fields (Fin.last 6))).conj
      (donorHistoryHas (s H) (bodyTraceSlots (s (r w)) (s (r z)) (fields 0) (s (r b)) (s (r free)) (fields 1)) prog))
    link (goal.rename r) ?_
  intro k Ξ s fields zf₂ lift rec
  let e := s ∘ r
  let prog : Fin 4 → Fin k := fun j => fields ((j.castAdd 1).natAdd 2)
  have row := Derives.conjL rec
  have after := Derives.conjR (.conjR row)
  have typed := Derives.conjL (.conjL (.conjR row))
  let q : HistoryProgram Ξ (s H) (e w) (e z) (e b) (e free) := ⟨fields 0,fields 1,prog,.conjR rec,typed⟩
  have instruction := negation_evaluation_from_instruction zf₂ (e w) (prog 0) (prog 1) (prog 2) (prog 3)
    (s (p.output 0)) (s (p.output 1)) (s (p.output 2)) (s (p.output 3)) (fields (Fin.last 6))
    typed (.conjL after) (.conjR (.conjR after)) (.conjL (.conjR after))
  have nativeHead : Derives Ξ (SyntaxLogicalSyntax.singleCode 4 (e w) (fields 1) (s p.compiled)) :=
    .conjR (.conjR (.conjR (.conjL row)))
  have move₂ {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (lift (move h))
  have align := SyntaxLogicalFields.single_fields zf₂ 4 (e w) (e x) (fields 1) (s p.compiled)
    (of_eq (omega_rename w e) (move₂ hw)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (lift top)) nativeHead
  have check := of_eq (donorHistoryChecked_rename _ _ s) (lift checked)
  have body := agrees _ _ _ (value_gives_read true (e x) (e c) (e t) q check align)
    (value_gives_read false (e x) (e c) (e t) q check align) (of_eq (coherent_rename _ _ _ _ _ _ _ e) (move₂ cx))
  have op := negation_evaluation_at_assignment zf₂ (e w) (e U) (e R) (e c) (e t) (prog 0) (s (p.output 0)) _
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ e) (move₂ valid)) instruction body
  have parent : Derives Ξ (signed bit (assignmentRootTruth (e w) (e c) (s (p.output 0)) (e t))) :=
    of_eq (by rw [signed_rename,assignmentRootTruth_rename]; rfl) (lift value)
  have result := negate_iff bit op parent
  exact of_eq (by simp only [goal,signed_rename,Formula.neg,Formula.rename,reads_rename,e,Function.comp_apply]) result

theorem good_negation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (SyntaxLogicalSyntax.singleCode 4 (v 0) x root))
    (child : Derives Γ (good v x)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move hd hf model
  have h := of_eq (good_rename v x r) (move child)
  have body := at_graph (r ∘ v) (r x) d f t (specialize _ _ _ _ h hd hf) model
  let yes := reads true (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  let no := reads false (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  let keep {P : Formula l} (hp : Derives Δ P) := add (add hp yes) no
  apply Derives.impI
  apply Derives.impI
  have step (bit : Bool) := negation_read (ZFContext.add (ZFContext.add zf₁ yes) no) bit _ _ d f (r x) (r root) _ _ _ t
    (keep (of_eq (omega_rename _ r) (move hw))) (keep (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move head)))
    (keep model) (keep body)
  exact .impE (step false (.hyp (Or.inl rfl))) (step true (.hyp (Or.inr (Or.inl rfl))))

private def bottom {m} (w root : Fin m) :=
  PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root

theorem good_bottom {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (bottom (v 0) root)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move _ _ model
  let yes := reads true (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  apply Derives.impI
  apply Derives.botE
  exact CheckerModel.false_read (ZFContext.add zf₁ yes) _ _ d f (r root) _ _ _ t (add (of_eq (omega_rename _ r) (move hw)) yes)
    (add (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move head)) yes) (add model yes) (.hyp (Or.inl rfl))

private def truth {m} (w root : Fin m) :=
  PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) w root

private theorem good_truth {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (truth (v 0) root)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move _ _ model
  let yes := reads true (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  let no := reads false (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  let keep {P : Formula l} (h : Derives Δ P) := add (add h yes) no
  apply Derives.impI
  apply Derives.impI
  exact CheckerConstant.no_false_truth (ZFContext.add (ZFContext.add zf₁ yes) no) _ _ d f (r root) _ _ _ t
    (keep (of_eq (omega_rename _ r) (move hw))) (keep (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move head)))
    (keep model) (.hyp (Or.inl rfl))

/-- The Project compiler targets native syntax at the given bound depth with
empty free context. This is the exact typing conclusion for every reading. -/
theorem typed_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bit : Bool)
    (w z d free root c t : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (read : Derives Γ (reads bit w z d free root c t)) : Derives Γ (FormulaCodeSyntax.formulaCode w root d z) := by
  refine with_read zf bit w z d free root c t read (FormulaCodeSyntax.formulaCode w root d z) ?_
  intro l Δ r H zf₁ p same move checked _
  have run := Derives.conjL (checked_donor_history_at_program zf₁ H p.node p.output checked p.present)
  have typed := ProjectCompilerTyping.output_type zf₁ (r w) p.source (r d) p.compiled (r z)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) run
  let pred := FormulaCodeSyntax.formulaCode (r w).castSucc (Fin.last l) (r d).castSucc (r z).castSucc
  have atValue (x : Fin l) : pred.instantiate x = FormulaCodeSyntax.formulaCode (r w) x (r d) (r z) := by
    simp only [pred,Formula.instantiate,FormulaCodeSyntax.formulaCode_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  exact of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r).symm
    (of_eq (atValue (r root)) (.eqSubst pred (eq_symm same) (of_eq (atValue p.compiled).symm typed)))

private def unreadable {m} (w z root : Fin m) : Formula m :=
  (empty z).conj (.all (FormulaCodeSyntax.formulaCode w.castSucc root.castSucc (Fin.last m) z.castSucc).neg)

private theorem unreadable_move {m l} (w z root : Fin m) (r : Fin m → Fin l) :
    (unreadable w z root).rename r = unreadable (r w) (r z) (r root) := by
  simp only [unreadable,Formula.neg,Formula.rename,empty_rename,FormulaCodeSyntax.formulaCode_rename,Formula.liftRen,
    Fin.lastCases_last,Fin.lastCases_castSucc]

private theorem good_unreadable {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (root : Fin m)
    (hw : Derives Γ (omega (v 0))) (bad : Derives Γ (unreadable (v 0) (v 1) root)) : Derives Γ (good v root) := by
  refine establish zf v root ?_
  intro l Δ r d f t zf₁ move _ _ _
  have filter := of_eq (unreadable_move _ _ _ r) (move bad)
  let yes := reads true (r (v 0)) (r (v 1)) d f (r root) (r (v 4)) t
  have excludes : Derives Δ (FormulaCodeSyntax.formulaCode (r (v 0)) (r root) d (r (v 1))).neg :=
    of_eq (by simp only [Formula.instantiate,Formula.neg,Formula.rename,FormulaCodeSyntax.formulaCode_rename,
      Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]) (Derives.allE d (.conjR filter))
  apply Derives.impI
  apply Derives.botE
  exact .impE (add excludes yes) (typed_read (ZFContext.add zf₁ yes) true _ _ d f (r root) (r (v 4)) t
    (add (of_eq (omega_rename _ r) (move hw)) yes) (add (.conjL filter) yes) (.hyp (Or.inl rfl)))

private def matrix : Formula 6 := good Fin.castSucc (Fin.last 5)

private theorem pred_good {m} (v : Fin 5 → Fin m) (x : Fin m) :
    MinimalPredicates.pred matrix v x = good v x := by
  simp only [MinimalPredicates.pred,matrix,good_rename,Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc]

private def binaryHead {m} (kind : Fin 4) (w root : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 2 (SyntaxLogicalSyntax.binaryCode kind (old 2 w) (slot 2 0) (slot 2 1) (old 2 root))

private def singleHead {m} (tag : Nat) (w root : Fin m) : Formula m := .ex
  (SyntaxLogicalSyntax.singleCode tag w.castSucc (Fin.last m) root.castSucc)

private def atomHead {m} (eq : Bool) (w root : Fin m) : Formula m :=
  let n := if eq then 2 else 3
  existsMany n (SyntaxNodeSyntax.constructor n (if eq then 3 else 2) (old n w) (slot n) (old n root))

private theorem atomHead_move {m l} (eq : Bool) (w root : Fin m) (r : Fin m → Fin l) :
    (atomHead eq w root).rename r = atomHead eq (r w) (r root) := by
  simp only [atomHead,existsMany_rename,SyntaxNodeSyntax.constructor_rename,lift_old,lift_slot]

private theorem good_atom {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (eq : Bool) (root : Fin m)
    (hw : Derives Γ (omega (v 0))) (head : Derives Γ (atomHead eq (v 0) root)) : Derives Γ (good v root) := by
  let n := if eq then 2 else 3
  refine NativeProofQuotation.eliminate_objects zf n (fun r xs =>
    SyntaxNodeSyntax.constructor n (if eq then 3 else 2) (r (v 0)) xs (r root)) head (good v root) ?_
  intro l Δ r xs zf₁ move hd
  apply of_eq (good_rename v root r).symm
  refine establish zf₁ (r ∘ v) (r root) ?_
  intro k Ξ s b f t zf₂ lift bw _ valid
  exact CheckerAtomReading.coherent_atom zf₂ eq _ _ b f _ _ _ _ t (s ∘ xs)
    (of_eq (omega_rename _ s) (lift (of_eq (omega_rename _ r) (move hw)))) bw
    (of_eq (SyntaxNodeSyntax.constructor_rename ..) (lift hd)) valid

def handled {m} (w z root : Fin m) : Formula m :=
  (binaryHead 0 w root).disj ((binaryHead 1 w root).disj ((binaryHead 2 w root).disj
    ((binaryHead 3 w root).disj ((singleHead 10 w root).disj ((singleHead 4 w root).disj
      ((bottom w root).disj ((truth w root).disj ((atomHead false w root).disj
        ((atomHead true w root).disj (unreadable w z root))))))))))

private theorem handled_rename {m l} (w z root : Fin m) (r : Fin m → Fin l) :
    (handled w z root).rename r = handled (r w) (r z) (r root) := by
  simp only [handled,binaryHead,singleHead,bottom,truth,atomHead_move,unreadable_move,PureQuotationSyntax.formula_rename,Formula.rename,HornBinderSyntax.existsMany_rename,
    SyntaxLogicalSyntax.binaryCode_rename,SyntaxLogicalSyntax.singleCode_rename,lift_old,lift_slot,
    Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]


private def covered {m} (w z n : Fin m) := (handled w z n).disj (singleHead 9 w n)

private theorem covered_move {m l} (w z n : Fin m) (r : Fin m → Fin l) :
    (covered w z n).rename r = covered (r w) (r z) (r n) := by
  simp only [covered,singleHead,Formula.rename,handled_rename,SyntaxLogicalSyntax.singleCode_rename,Formula.liftRen,
    Fin.lastCases_castSucc,Fin.lastCases_last]

open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
attribute [local implicit_reducible] SetTheory.signature SetTheory.Definitional.Project.FirstOrderSemantics.reduct

private theorem typed_cover {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    {m} (v : Fin m → M.Carrier .set) (w z n d : Fin m)
    (ow : Formula.Realize (SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v (omega w))
    (typed : Formula.Realize (SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v (FormulaCodeSyntax.formulaCode w n d z)) :
    Formula.Realize (SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v (covered w z n) := by
  let E := (SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem
  have rows := SourceInterpretation.read v (Derives.conjR (.impE (.conjL (FormulaCodeRecursive.recursive_iff
    (SourceInterpretation.zf hM v) w n d z (.hyp ow))) (.hyp typed)))
  have single (tag : Nat) (adv : Bool) (h : Formula.Realize E v (FormulaCodeRecursiveSyntax.singleCase tag adv w d z n)) :
      Formula.Realize E v (singleHead tag w n) := by
    obtain ⟨_,u,hu⟩ := h
    exact ⟨u,hu.1⟩
  have bin (kind : Fin 4) (h : Formula.Realize E v (FormulaCodeRecursiveSyntax.binaryCase kind w d z n)) :
      Formula.Realize E v (binaryHead kind w n) := by
    obtain ⟨_,u,y,hu⟩ := h
    exact ⟨u,y,hu.1⟩
  rcases rows with h | h | h | h | h | h | h | h
  · rcases h with (h | h) | (h | h)
    · have hb : Formula.Realize E v (bottom w n) := SourceInterpretation.read v
        (OriginalQuotationNodeFields.tree_of_constructor 0 [] w n Fin.elim0 (.eqRefl w) (.hyp h.2))
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))))
    · have ht : Formula.Realize E v (truth w n) := SourceInterpretation.read v
        (OriginalQuotationNodeFields.tree_of_constructor 1 [] w n Fin.elim0 (.eqRefl w) (.hyp h.2))
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))))))
    · obtain ⟨_,s,x,y,fields⟩ := h
      have key : @slot m 3 = SyntaxAtomSyntax.three (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)) := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      have ha : Formula.Realize E v (atomHead false w n) := by
        refine ⟨s,x,y,?_⟩
        change Formula.Realize E _ (SyntaxNodeSyntax.constructor 3 2 _ (slot 3) _)
        rw [key]
        exact fields.2
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))
    · obtain ⟨_,x,y,fields⟩ := h
      have key : @slot m 2 = SyntaxAtomSyntax.two (Fin.last m).castSucc (Fin.last (m+1)) := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
      have ha : Formula.Realize E v (atomHead true w n) := by
        refine ⟨x,y,?_⟩
        change Formula.Realize E _ (SyntaxNodeSyntax.constructor 2 3 _ (slot 2) _)
        rw [key]
        exact fields.2
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (single 4 false h)))))))
  · exact Or.inl (Or.inl (bin 0 h))
  · exact Or.inl (Or.inr (Or.inl (bin 1 h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (bin 2 h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (bin 3 h)))))
  · exact Or.inr (single 9 true h)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (single 10 true h))))))

private theorem dispatch {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) : Derives Γ (covered w z n) := by
  let law := (omega w).imp ((empty z).imp (covered w z n))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics _ _).mpr
    intro v ow ez
    let E := (SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem
    let r := Fin.castSucc (n := m)
    let env (x : M.Carrier .set) := Fin.lastCases (motive := fun _ => M.Carrier .set) x v
    have keep (x : M.Carrier .set) (i : Fin m) : env x (r i) = v i := Fin.lastCases_castSucc ..
    by_cases present : ∃ x, Formula.Realize E (env x) (FormulaCodeSyntax.formulaCode (r w) (r n) (Fin.last m) (r z))
    · obtain ⟨d,hd⟩ := present
      have up := CheckerAtomReading.move r (keep d) ow
      rw [omega_rename] at up
      have hit := typed_cover hM (env d) (r w) (r z) (r n) (Fin.last m) up hd
      rw [← covered_move w z n r,DefinableMinimaChoice.realize_rename,show (fun i => env d (r i)) = v from funext (keep d)] at hit
      exact hit
    · have bad : Formula.Realize E v (unreadable w z n) := ⟨ez,fun d h => present ⟨d,h⟩⟩
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bad)))))))))))
  have useLaw := of_eq (Reverse.source_rename_id law) (specialize_native zf w law id cert)
  exact .impE (.impE useLaw hw) hz

private theorem child_good {m} {Γ : Context m} (v : Fin 5 → Fin m) (root x : Fin m)
    (below : Derives Γ (SetInductionSyntax.below matrix v root)) (less : Derives Γ (.mem x root)) :
    Derives Γ (good v x) :=
  of_eq (pred_good v x) (.impE (SetInductionSyntax.below_at matrix v root x below) less)

private theorem solved_cases {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (root : Fin m)
    (hw : Derives Γ (omega (v 0))) (below : Derives Γ (SetInductionSyntax.below matrix v root)) :
    Derives Γ ((handled (v 0) (v 1) root).imp (good v root)) := by
  have binary (kind : Fin 4) : Derives Γ ((binaryHead kind (v 0) root).imp (good v root)) := by
    let H := binaryHead kind (v 0) root
    apply Derives.impI
    refine NativeProofQuotation.eliminate_objects (ZFContext.add zf H) 2
      (fun r xs => SyntaxLogicalSyntax.binaryCode kind (r (v 0)) (xs 0) (xs 1) (r root))
      (.hyp (Or.inl rfl)) (good v root) ?_
    intro l Δ r xs zf₁ move head
    have ow := of_eq (omega_rename _ r) (move (add hw H))
    have bounds := SyntaxLogicalFields.binary_bounds zf₁ kind _ _ _ _ ow head
    have prior := of_eq (SetInductionSyntax.below_rename matrix v root r) (move (add below H))
    exact of_eq (good_rename v root r).symm (good_binary zf₁ (r ∘ v) kind _ _ _ ow head
      (child_good _ _ _ prior (.conjL bounds)) (child_good _ _ _ prior (.conjR bounds)))
  have unary (tag : Nat) (branch : tag = 4 ∨ tag = 10) : Derives Γ ((singleHead tag (v 0) root).imp (good v root)) := by
    let H := singleHead tag (v 0) root
    apply Derives.impI
    refine NativeProofQuotation.eliminate_objects (ZFContext.add zf H) 1
      (fun r xs => SyntaxLogicalSyntax.singleCode tag (r (v 0)) (xs 0) (r root))
      (.hyp (Or.inl rfl)) (good v root) ?_
    intro l Δ r xs zf₁ move head
    have ow := of_eq (omega_rename _ r) (move (add hw H))
    have strict := SyntaxLogicalFields.single_bound zf₁ tag _ _ _ ow head
    have prior := of_eq (SetInductionSyntax.below_rename matrix v root r) (move (add below H))
    apply of_eq (good_rename v root r).symm
    rcases branch with rfl | rfl
    · exact good_negation zf₁ (r ∘ v) _ _ ow head (child_good _ _ _ prior strict)
    · exact good_exists zf₁ (r ∘ v) _ _ ow head (child_good _ _ _ prior strict)
  have bot : Derives Γ ((bottom (v 0) root).imp (good v root)) := .impI
    (good_bottom (ZFContext.add zf _) v root (add hw _) (.hyp (Or.inl rfl)))
  have top : Derives Γ ((truth (v 0) root).imp (good v root)) := .impI
    (good_truth (ZFContext.add zf _) v root (add hw _) (.hyp (Or.inl rfl)))
  have invalid : Derives Γ ((unreadable (v 0) (v 1) root).imp (good v root)) := .impI
    (good_unreadable (ZFContext.add zf _) v root (add hw _) (.hyp (Or.inl rfl)))
  have atom (eq : Bool) : Derives Γ ((atomHead eq (v 0) root).imp (good v root)) := .impI
    (good_atom (ZFContext.add zf _) v eq root (add hw _) (.hyp (Or.inl rfl)))
  exact OriginalAtomicRunDispatch.disj_imp (binary 0) (OriginalAtomicRunDispatch.disj_imp (binary 1)
    (OriginalAtomicRunDispatch.disj_imp (binary 2) (OriginalAtomicRunDispatch.disj_imp (binary 3)
      (OriginalAtomicRunDispatch.disj_imp (unary 10 (Or.inr rfl)) (OriginalAtomicRunDispatch.disj_imp (unary 4 (Or.inl rfl))
        (OriginalAtomicRunDispatch.disj_imp bot (OriginalAtomicRunDispatch.disj_imp top
          (OriginalAtomicRunDispatch.disj_imp (atom false) (OriginalAtomicRunDispatch.disj_imp (atom true) invalid)))))))))

/-- Exactly the other original heads remain. Their step can use the conclusion
at every smaller code and can specialize it to arbitrary scopes and assignments. -/
def remaining {m} (v : Fin 5 → Fin m) : Formula m :=
  .all ((SetInductionSyntax.below matrix (paramsUp v) (Fin.last m)).imp
    ((handled (v 0).castSucc (v 1).castSucc (Fin.last m)).neg.imp (good (paramsUp v) (Fin.last m))))

private theorem remaining_at {m} {Γ : Context m} (v : Fin 5 → Fin m) (x : Fin m)
    (h : Derives Γ (remaining v)) : Derives Γ ((SetInductionSyntax.below matrix v x).imp
      ((handled (v 0) (v 1) x).neg.imp (good v x))) := by
  simpa only [remaining,Formula.instantiate,Formula.neg,Formula.rename,handled_rename,
    SetInductionSyntax.below_rename,good_rename,paramsUp,Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]
    using Derives.allE x h

private theorem remaining_move {m l} (v : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (remaining v).rename r = remaining (r ∘ v) := by
  simp only [remaining,Formula.neg,Formula.rename,handled_rename,SetInductionSyntax.below_rename,
    good_rename,paramsUp,Function.comp_def,Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem all_codes {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m)
    (hw : Derives Γ (omega (v 0))) (other : Derives Γ (remaining v)) :
    Derives Γ (SetInductionSyntax.holds matrix v) := by
  apply SetInduction.all_holds matrix v (ZFContext.separation zf matrix.neg)
    (ZFContext.arithmetic zf).base.foundation (ZFContext.closed zf ObjectTransitiveCover.source_cover)
  apply Derives.allI
  apply Derives.impI
  let r := Fin.castSucc (n := m)
  let u := paramsUp v
  let x := Fin.last m
  let B := SetInductionSyntax.below matrix u x
  let Δ := Context.add B (Context.image Formula.raise Γ)
  have low : Derives Δ B := .hyp (Or.inl rfl)
  have ow := of_eq (omega_rename _ r) (under hw B)
  have rest := of_eq (remaining_move v r) (under other B)
  have solved := solved_cases (ZFContext.under zf B) u x ow low
  have unhandled := Derives.impE (remaining_at u x rest) low
  apply of_eq (pred_good u x).symm
  apply SourcePropositional.by_cases (handled (u 0) (u 1) x)
  · exact .impE (add solved _) (.hyp (Or.inl rfl))
  · exact .impE (add unhandled _) (.hyp (Or.inl rfl))

def uniformLaw : Sentence :=
  ((omega (0 : Fin 5)).imp ((remaining id).imp (SetInductionSyntax.holds matrix id))).close

theorem uniform_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence uniformLaw) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact all_codes (ZFContext.add (ZFContext.add (ZFContext.source_ZF 5) _) _) id
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem all_readings {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1))) :
    Derives Γ (SetInductionSyntax.holds matrix v) := by
  apply SetInduction.all_holds matrix v (ZFContext.separation zf matrix.neg)
    (ZFContext.arithmetic zf).base.foundation (ZFContext.closed zf ObjectTransitiveCover.source_cover)
  apply Derives.allI
  apply Derives.impI
  let u := paramsUp v
  let n := Fin.last m
  let B := SetInductionSyntax.below matrix u n
  let Δ := Context.add B (Context.image Formula.raise Γ)
  have below : Derives Δ B := .hyp (Or.inl rfl)
  have ow := of_eq (omega_rename _ Fin.castSucc) (under hw B)
  have zero := of_eq (empty_rename _ Fin.castSucc) (under hz B)
  have base := ZFContext.under zf B
  have splits := dispatch base (u 0) (u 1) n ow zero
  have oldCases := solved_cases base u n ow below
  apply of_eq (pred_good u n).symm
  apply Derives.disjE splits
  · exact .impE (add oldCases _) (.hyp (Or.inl rfl))
  · let H := singleHead 9 (u 0) n
    refine NativeProofQuotation.eliminate_objects (ZFContext.add base H) 1
      (fun r xs => SyntaxLogicalSyntax.singleCode 9 (r (u 0)) (xs 0) (r n))
      (.hyp (Or.inl rfl)) (good u n) ?_
    intro l Ξ r xs zf₁ move head
    have nat := of_eq (omega_rename _ r) (move (add ow H))
    have z := of_eq (empty_rename _ r) (move (add zero H))
    have lower := of_eq (SetInductionSyntax.below_rename matrix u n r) (move (add below H))
    have inside := SyntaxLogicalFields.single_bound zf₁ 9 _ _ _ nat head
    exact of_eq (good_rename u n r).symm (good_forall zf₁ (r ∘ u) _ _ nat z head (child_good _ _ _ lower inside))

/-- Positive and negative readings of the same native formula code agree on
every valid assignment, uniformly in the internal code and both scopes. -/
def allReadingsLaw : Sentence :=
  ((omega (0 : Fin 5)).imp ((empty 1).imp (SetInductionSyntax.holds matrix id))).close

theorem all_readings_kernel : FirstOrder.Derives nativeZF [] (Translation.sentence allReadingsLaw) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact all_readings (ZFContext.add (ZFContext.add (ZFContext.source_ZF 5) _) _) id
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem at_all_assignments {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x b f : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (hb : Derives Γ (.mem b (v 0))) (hf : Derives Γ (.mem f (v 0))) :
    Derives Γ (allAssignments (v 0) (v 1) b f x (v 2) (v 3) (v 4)) := by
  have atCode := of_eq (pred_good v x) (SetInductionSyntax.holds_at matrix v x (all_readings zf v hw hz))
  exact specialize v x b f atCode hb hf

theorem at_assignment {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (x b f t : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (hb : Derives Γ (.mem b (v 0))) (hf : Derives Γ (.mem f (v 0)))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ (coherent (v 0) (v 1) b f x (v 4) t) := by
  exact at_graph v x b f t (at_all_assignments zf v x b f hw hz hb hf) model

/-- Modus ponens on the original checker's open judgment, after its actual
free variables have been reified in the common bound scope. -/
theorem open_modus_ponens {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m)
    (b t n x y N X Y : Fin m) (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (hb : Derives Γ (.mem b (v 0)))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 (v 0) x y n))
    (rn : Derives Γ (ForcingOpenCode.reified (v 0) (v 1) b n N))
    (rx : Derives Γ (ForcingOpenCode.reified (v 0) (v 1) b x X))
    (ry : Derives Γ (ForcingOpenCode.reified (v 0) (v 1) b y Y))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t))
    (left : Derives Γ (CheckerModel.readAt (v 0) (v 1) b (v 1) X (v 4) t))
    (imp : Derives Γ (CheckerModel.readAt (v 0) (v 1) b (v 1) N (v 4) t)) :
    Derives Γ (CheckerModel.readAt (v 0) (v 1) b (v 1) Y (v 4) t) := by
  have zw := OmegaStructureAlgebra.zero_member (v 0) (v 1) (ZFContext.arithmetic zf).base.extensionality hw hz
  have same := at_assignment zf v X b (v 1) t hw hz hb zw model
  have reified := ForcingOpenCode.reified_binary zf 2 (v 0) (v 1) b n x y N X Y hw head rn rx ry
  exact modus_ponens zf _ _ b _ X Y N _ _ _ t hw reified model same left imp

end PPAC.Migration.CheckerInduction
