import PPAC.Migration.CheckerModel

namespace PPAC.Migration.CheckerBinary
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace
open SyntaxRenameQuerySyntax (of_eq)
open HornBinderSyntax (existsMany existsMany_rename old slot lift_old lift_slot assign_old assign_slot)
set_option maxRecDepth 16384
set_option autoImplicit false

def signed {m : Nat} (bit : Bool) (p : Formula m) : Formula m := if bit then p else p.neg

theorem signed_rename {m l} (bit : Bool) (p : Formula m) (r : Fin m → Fin l) :
    (signed bit p).rename r = signed bit (p.rename r) := by cases bit <;> rfl

private theorem frame_comp {A B : Type} (r : A → B) (w z raw b free root : A) :
    (fun j => r (bodyTraceSlots w z raw b free root j)) = bodyTraceSlots (r w) (r z) (r raw) (r b) (r free) (r root) := by
  funext j
  refine Fin.cases rfl (fun k => ?_) j
  exact congrFun (codeSlots_comp r z raw b free root) k

def record {m : Nat} (w z b free root : Fin m) (xs : Fin 5 → Fin m) : Formula m :=
  bodyDonorAt compiledDonorHistoryEvidence (bodyTraceSlots w z (xs 0) b free root) (fun j => xs j.succ)

theorem record_rename {m l} (w z b free root : Fin m) (xs : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (record w z b free root xs).rename r = record (r w) (r z) (r b) (r free) (r root) (r ∘ xs) := by
  let node := bodyTraceSlots w z (xs 0) b free root
  let prog : Fin 4 → Fin m := fun j => xs j.succ
  have h : (fun i => r (Fin.addCases (m := 6) (n := 4) node prog i)) = Fin.addCases (r ∘ node) (r ∘ prog) := by
    funext i
    refine Fin.addCases (m := 6) (n := 4) (fun _ => ?_) (fun _ => ?_) i <;> simp only [Function.comp_apply,Fin.addCases_left,Fin.addCases_right]
  simp only [record,bodyDonorAt,Formula.rename,rename_comp,codeSlots_comp]
  rw [h]
  rw [show r ∘ node = _ from frame_comp r w z (xs 0) b free root]
  rfl

def reads {m : Nat} (bit : Bool) (w z b free root c t : Fin m) : Formula m :=
  existsMany 5 ((record (old 5 w) (old 5 z) (old 5 b) (old 5 free) (old 5 root) (slot 5)).conj
    (signed bit (assignmentRootTruth (old 5 w) (old 5 c) (slot 5 1) (old 5 t))))

theorem reads_pos {m : Nat} (w z b free root c t : Fin m) :
    reads true w z b free root c t = CheckerModel.readAt w z b free root c t := rfl

theorem reads_rename {m l} (bit : Bool) (w z b free root c t : Fin m) (r : Fin m → Fin l) :
    (reads bit w z b free root c t).rename r = reads bit (r w) (r z) (r b) (r free) (r root) (r c) (r t) := by
  have h : HornBinderSyntax.lift 5 r ∘ slot 5 = slot 5 := funext (lift_slot 5 r)
  simp only [reads,existsMany_rename,Formula.rename,record_rename,signed_rename,assignmentRootTruth_rename,lift_old,lift_slot,h]

private def historyEntry {m : Nat} (node : Fin 6 → Fin m) (prog : Fin 4 → Fin m) : Formula m :=
  .ex ((donorHistoryChecked donorCheckedEntry (Fin.last m)).conj
    (donorHistoryHas (Fin.last m) (Fin.castSucc ∘ node) (Fin.castSucc ∘ prog)))

private theorem entry_rename {m l} (node : Fin 6 → Fin m) (prog : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (historyEntry node prog).rename r = historyEntry (r ∘ node) (r ∘ prog) := by
  simp only [historyEntry,Formula.rename,donorHistoryChecked_rename,donorHistoryHas_rename,Formula.liftRen,
    Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem record_of_history {m} {Γ : Context m} {H w z b free : Fin m}
    (p : HistoryProgram Γ H w z b free) (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H)) :
    Derives Γ (record w z b free p.compiled (Fin.cases p.source p.output)) := by
  have base : compiledDonorHistoryEvidence = historyEntry (Fin.castAdd 4) (Fin.natAdd 6) := rfl
  have left : (Fin.addCases p.node p.output) ∘ Fin.castAdd 4 = p.node := by funext i; simp only [Function.comp_apply,Fin.addCases_left]
  have right : (Fin.addCases p.node p.output) ∘ Fin.natAdd 6 = p.output := by funext i; simp only [Function.comp_apply,Fin.addCases_right]
  have entry : Derives Γ (historyEntry p.node p.output) := by
    apply Derives.exI H
    simpa only [Formula.instantiate,Formula.rename,donorHistoryChecked_rename,donorHistoryHas_rename,
Fin.lastCases_last,Fin.lastCases_castSucc,id_eq,Function.comp_def,HistoryProgram.node] using Derives.conjI checked p.present
  have atSlots : compiledDonorHistoryEvidence.rename (Fin.addCases p.node p.output) = historyEntry p.node p.output := calc
    _ = (historyEntry (Fin.castAdd 4) (Fin.natAdd 6)).rename (Fin.addCases p.node p.output) :=
      congrArg (fun q : Formula 10 => q.rename (Fin.addCases (motive := fun _ => Fin m) p.node p.output)) base
    _ = historyEntry (Fin.addCases p.node p.output ∘ Fin.castAdd 4) (Fin.addCases p.node p.output ∘ Fin.natAdd 6) :=
      entry_rename _ _ _
    _ = historyEntry p.node p.output := by rw [left,right]
  exact .conjI p.typed (of_eq atSlots.symm entry)

theorem read_of_record {m} {Γ : Context m} (bit : Bool) (w z b free n c t raw : Fin m) (code : Fin 4 → Fin m)
    (row : Derives Γ (bodyDonorAt compiledDonorHistoryEvidence (bodyTraceSlots w z raw b free n) code))
    (value : Derives Γ (signed bit (assignmentRootTruth w c (code 0) t))) :
    Derives Γ (reads bit w z b free n c t) := by
  let xs : Fin 5 → Fin m := Fin.cases raw code
  have right : (fun j => xs j.succ) = code := funext (fun j => Fin.cases_succ j)
  have registered : Derives Γ (record w z b free n xs) := by
    unfold record
    rw [right]
    exact row
  apply HornBinderRules.intro_many 5 _ xs
  simpa only [Formula.rename,record_rename,signed_rename,assignmentRootTruth_rename,assign_old,assign_slot,
    Function.comp_def,show xs 1 = code 0 from Fin.cases_succ 0] using Derives.conjI registered value

theorem read_intro {m} {Γ : Context m} (bit : Bool) {H w z b free : Fin m} (c t : Fin m)
    (p : HistoryProgram Γ H w z b free) (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (value : Derives Γ (signed bit (assignmentRootTruth w c (p.output 0) t))) :
    Derives Γ (reads bit w z b free p.compiled c t) := by
  let xs : Fin 5 → Fin m := Fin.cases p.source p.output
  apply HornBinderRules.intro_many 5 _ xs
  have ix : xs 1 = p.output 0 := Fin.cases_succ 0
  simpa only [Formula.rename,record_rename,signed_rename,assignmentRootTruth_rename,assign_old,assign_slot,
    Function.comp_def,ix,xs] using
    (Derives.conjI (record_of_history p checked) value)

theorem with_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bit : Bool) (w z b free root c t : Fin m)
    (read : Derives Γ (reads bit w z b free root c t)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      ∀ p : HistoryProgram Δ H (r w) (r z) (r b) (r free),
      Derives Δ (.equal (r root) p.compiled) →
      (∀ {q}, Derives Γ q → Derives Δ (q.rename r)) → Derives Δ (donorHistoryChecked donorCheckedEntry H) →
      Derives Δ (signed bit (assignmentRootTruth (r w) (r c) (p.output 0) (r t))) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 5 (fun r xs => (record (r w) (r z) (r b) (r free) (r root) xs).conj
    (signed bit (assignmentRootTruth (r w) (r c) (xs 1) (r t)))) read out ?_
  intro l Δ r xs zf₁ move row
  let node := bodyTraceSlots (r w) (r z) (xs 0) (r b) (r free) (r root)
  let prog : Fin 4 → Fin l := fun j => xs j.succ
  have packed : Derives Δ (bodyDonorAt compiledDonorHistoryEvidence node prog) := .conjL row
  have typed := Derives.conjL packed
  have truth : Derives Δ (signed bit (assignmentRootTruth (r w) (r c) (prog 0) (r t))) := .conjR row
  refine with_compiled_donor_history_evidence zf₁ node prog packed (out.rename r) ?_
  intro k Ξ s H zf₂ carry checked found
  have known := of_eq (congrArg (fun frame => donorHistoryHas H frame (s ∘ prog)) (frame_comp s _ _ _ _ _ _)) found
  let p : HistoryProgram Ξ H (s (r w)) (s (r z)) (s (r b)) (s (r free)) :=
    ⟨s (xs 0),s (r root),s ∘ prog,known,of_eq (by simp only [rename_comp,codeSlots_comp]; rfl) (carry typed)⟩
  refine of_eq (rename_comp out r s).symm (use (s ∘ r) H zf₂ p (.eqRefl _) ?_ checked ?_)
  · intro q hq
    exact of_eq (rename_comp q r s) (carry (move hq))
  · exact of_eq (by rw [signed_rename,assignmentRootTruth_rename]; rfl) (carry truth)

private theorem read_subst {m} {Γ : Context m} (bit : Bool) (w z b free x y c t : Fin m)
    (eqn : Derives Γ (.equal x y)) (given : Derives Γ (reads bit w z b free x c t)) :
    Derives Γ (reads bit w z b free y c t) := by
  let pred := reads bit w.castSucc z.castSucc b.castSucc free.castSucc (Fin.last m) c.castSucc t.castSucc
  have atValue (v : Fin m) : pred.instantiate v = reads bit w z b free v c t := by
    simp only [pred,Formula.instantiate,reads_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  exact of_eq (atValue y) (.eqSubst pred eqn (of_eq (atValue x).symm given))

def coherent {m : Nat} (w z b free x c t : Fin m) : Formula m :=
  (reads true w z b free x c t).imp (reads false w z b free x c t).neg

theorem coherent_rename {m l} (w z b free x c t : Fin m) (s : Fin m → Fin l) :
    (coherent w z b free x c t).rename s = coherent (s w) (s z) (s b) (s free) (s x) (s c) (s t) := by
  simp only [coherent,Formula.neg,Formula.rename,reads_rename]

theorem value_gives_read {m} {Γ : Context m} (bit : Bool) {H w z b free : Fin m}
    (x c t : Fin m) (p : HistoryProgram Γ H w z b free) (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (idCode : Derives Γ (.equal x p.compiled)) :
    Derives Γ ((signed bit (assignmentRootTruth w c (p.output 0) t)).imp (reads bit w z b free x c t)) := by
  apply Derives.impI
  let S := signed bit (assignmentRootTruth w c (p.output 0) t)
  let next : HistoryProgram (Context.add S Γ) H w z b free := ⟨p.source,p.compiled,p.output,add p.present S,add p.typed S⟩
  exact read_subst bit w z b free p.compiled x c t (add (eq_symm idCode) S)
    (read_intro bit c t next (add checked S) (.hyp (Or.inl rfl)))

theorem agrees {m} {Γ : Context m} (p yes no : Formula m) (hp : Derives Γ (p.imp yes))
    (hn : Derives Γ (p.neg.imp no)) (coh : Derives Γ (yes.imp no.neg)) : Derives Γ (p.iff yes) := by
  refine .conjI hp (.impI (.classical ?_))
  have refute := add (add coh yes) p.neg
  have falseValue := add (add hn yes) p.neg
  exact .impE (.impE refute (.hyp (Or.inr (Or.inl rfl)))) (.impE falseValue (.hyp (Or.inl rfl)))

theorem negate_iff {m} {Γ : Context m} (bit : Bool) {p q : Formula m} (law : Derives Γ (p.iff q))
    (value : Derives Γ (signed bit p)) : Derives Γ (signed bit q) := by
  cases bit
  · exact .impI (.impE (add value q) (.impE (add (.conjR law) q) (.hyp (Or.inl rfl))))
  · exact .impE (.conjL law) value

private theorem binary_rename {m l} (kind : Fin 4) (p q : Formula m) (r : Fin m → Fin l) :
    (assignmentBinary kind p q).rename r = assignmentBinary kind (p.rename r) (q.rename r) := by
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) kind

/-- Coherence at the two actual numeric child codes determines the truth of any
registered parent program, regardless of the raw preimage and compiled history. -/
theorem binary_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bit : Bool) (kind : Fin 4)
    (w z b free x y root U R c t : Fin m) (hw : Derives Γ (omega w))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y root))
    (model : Derives Γ (existsEvaluationInputAt w U R c t))
    (cx : Derives Γ (coherent w z b free x c t)) (cy : Derives Γ (coherent w z b free y c t))
    (rd : Derives Γ (reads bit w z b free root c t)) :
    Derives Γ (signed bit (assignmentBinary kind (reads true w z b free x c t) (reads true w z b free y c t))) := by
  let goal := signed bit (assignmentBinary kind (reads true w z b free x c t) (reads true w z b free y c t))
  refine with_read zf bit w z b free root c t rd goal ?_
  intro l Δ r H zf₁ p same move checked value
  have ow := of_eq (omega_rename _ r) (move hw)
  have shape := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move head)
  refine p.with_binary kind zf₁ ow checked (r root) (r x) (r y) same shape (goal.rename r) ?_
  intro k Ξ s zf₂ lift pair left right
  let e := s ∘ r
  have transport {P : Formula m} (hp : Derives Γ P) := of_eq (rename_comp P r s) (lift (move hp))
  have valid := of_eq (existsEvaluationInputAt_rename _ _ _ _ _ e) (transport model)
  have check := of_eq (donorHistoryChecked_rename _ H s) (lift checked)
  have child (v : Fin m) (q : HistoryProgram Ξ (s H) (e w) (e z) (e b) (e free))
      (sameCode : Derives Ξ (.equal (e v) q.compiled)) (ch : Derives Γ (coherent w z b free v c t)) :
      Derives Ξ ((assignmentRootTruth (e w) (e c) (q.output 0) (e t)).iff
        (reads true (e w) (e z) (e b) (e free) (e v) (e c) (e t))) :=
    agrees _ _ _ (value_gives_read true (e v) (e c) (e t) q check sameCode)
      (value_gives_read false (e v) (e c) (e t) q check sameCode) (of_eq (coherent_rename _ _ _ _ _ _ _ e) (transport ch))
  have eqv := binary_evaluation_at_assignment zf₂ kind (e w) (e U) (e R) (e c) (e t)
    (pair.left.output 0) (pair.right.output 0) (s (p.output 0)) _ _ valid pair.evaluation
    (child x pair.left left cx) (child y pair.right right cy)
  have parent := of_eq (by rw [signed_rename,assignmentRootTruth_rename]) (lift value)
  have result := negate_iff bit eqv parent
  exact of_eq (by simp only [goal,signed_rename,binary_rename,reads_rename,e,Function.comp_apply]) result

theorem binary_coherent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4)
    (w z b free x y root U R c t : Fin m) (hw : Derives Γ (omega w))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y root)) (model : Derives Γ (existsEvaluationInputAt w U R c t))
    (cx : Derives Γ (coherent w z b free x c t)) (cy : Derives Γ (coherent w z b free y c t)) :
    Derives Γ (coherent w z b free root c t) := by
  apply Derives.impI
  apply Derives.impI
  let yes := reads true w z b free root c t
  let no := reads false w z b free root c t
  let keep {P : Formula m} (hp : Derives Γ P) := add (add hp yes) no
  have step (bit : Bool) := binary_read (ZFContext.add (ZFContext.add zf yes) no) bit kind w z b free x y root U R c t
    (keep hw) (keep head) (keep model) (keep cx) (keep cy)
  exact .impE (step false (.hyp (Or.inl rfl))) (step true (.hyp (Or.inr (Or.inl rfl))))

/-- A positive implication reading always exhibits either a negative reading of
its exact antecedent or a positive reading of its exact consequent. -/
theorem implication_alternatives {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b free x y root U R c t : Fin m) (hw : Derives Γ (omega w))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w x y root))
    (model : Derives Γ (existsEvaluationInputAt w U R c t))
    (rd : Derives Γ (reads true w z b free root c t)) :
    Derives Γ ((reads false w z b free x c t).disj (reads true w z b free y c t)) := by
  let goal := (reads false w z b free x c t).disj (reads true w z b free y c t)
  refine with_read zf true w z b free root c t rd goal ?_
  intro l Δ r H zf₁ p same move checked value
  refine p.with_binary 2 zf₁ (of_eq (omega_rename w r) (move hw)) checked (r root) (r x) (r y)
    same (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move head)) (goal.rename r) ?_
  intro k Ξ s zf₂ lift pair left right
  let e := s ∘ r
  have assigned := of_eq (existsEvaluationInputAt_rename _ _ _ _ _ e) (of_eq (rename_comp _ r s) (lift (move model)))
  have check := of_eq (donorHistoryChecked_rename _ H s) (lift checked)
  let A := assignmentRootTruth (e w) (e c) (pair.left.output 0) (e t)
  let B := assignmentRootTruth (e w) (e c) (pair.right.output 0) (e t)
  have refl (P : Formula k) : Derives Ξ (P.iff P) := .conjI (.impI (.hyp (Or.inl rfl))) (.impI (.hyp (Or.inl rfl)))
  have op := binary_evaluation_at_assignment zf₂ 2 (e w) (e U) (e R) (e c) (e t) _ _ _ A B assigned pair.evaluation (refl A) (refl B)
  have parent : Derives Ξ (assignmentRootTruth (e w) (e c) (s (p.output 0)) (e t)) :=
    of_eq (assignmentRootTruth_rename _ _ _ _ s) (lift value)
  have imp : Derives Ξ (A.imp B) := .impE (.conjL op) parent
  have xneg := value_gives_read false (e x) (e c) (e t) pair.left check left
  have ypos := value_gives_read true (e y) (e c) (e t) pair.right check right
  simp only [goal,Formula.rename,reads_rename]
  apply SourcePropositional.by_cases A
  · exact .disjR (.impE (add ypos A) (.impE (add imp A) (.hyp (Or.inl rfl))))
  · exact .disjL (.impE (add xneg A.neg) (.hyp (Or.inl rfl)))

/-- The only cross-record comparison needed by modus ponens is at A. -/
theorem modus_ponens {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b free x y root U R c t : Fin m) (hw : Derives Γ (omega w))
    (head : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two x y) root))
    (model : Derives Γ (existsEvaluationInputAt w U R c t))
    (cx : Derives Γ (coherent w z b free x c t)) (hx : Derives Γ (CheckerModel.readAt w z b free x c t))
    (hi : Derives Γ (CheckerModel.readAt w z b free root c t)) : Derives Γ (CheckerModel.readAt w z b free y c t) := by
  have cases := implication_alternatives zf w z b free x y root U R c t hw head model hi
  apply Derives.disjE cases
  · exact .botE (.impE (add (.impE cx hx) _) (.hyp (Or.inl rfl)))
  · exact .hyp (Or.inl rfl)

def binaryLaw {m : Nat} (kind : Fin 4) (w z b free x y root U R c t : Fin m) : Sentence :=
  ((omega w).imp ((SyntaxLogicalSyntax.binaryCode kind w x y root).imp ((existsEvaluationInputAt w U R c t).imp
    ((coherent w z b free x c t).imp ((coherent w z b free y c t).imp (coherent w z b free root c t)))))).close

theorem binary_kernel {m} (kind : Fin 4) (w z b free x y root U R c t : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (binaryLaw kind w z b free x y root U R c t)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  iterate 5 apply Derives.impI
  exact binary_coherent (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) _) _) _) _) _)
    kind w z b free x y root U R c t (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inr (Or.inr (Or.inl rfl))))
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

def mpLaw {m : Nat} (w z b free x y root U R c t : Fin m) : Sentence :=
  ((omega w).imp ((SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two x y) root).imp ((existsEvaluationInputAt w U R c t).imp
    ((coherent w z b free x c t).imp ((CheckerModel.readAt w z b free x c t).imp
      ((CheckerModel.readAt w z b free root c t).imp (CheckerModel.readAt w z b free y c t))))))).close

theorem mp_kernel {m} (w z b free x y root U R c t : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (mpLaw w z b free x y root U R c t)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  exact modus_ponens (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) _) _) _) _) _) _)
    w z b free x y root U R c t (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

end PPAC.Migration.CheckerBinary
