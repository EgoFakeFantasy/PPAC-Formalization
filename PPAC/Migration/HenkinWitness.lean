import PPAC.Migration.HenkinConditions
import PPAC.Migration.ForcingFreshOpeningInverse
import PPAC.Migration.ForcingExistentialTransfer
import PPAC.Migration.InternalProofUniversal
import PPAC.Migration.Internal.SyntaxTopFormulaLogicalEndpoints

namespace PPAC.Migration.HenkinWitness
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open InternalProofConjunction (proved proved_rename)
open InternalProofBackground (implication implication_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename singleCode singleCode_rename)
open SyntaxTopFormulaSyntax (abstracted abstracted_rename)
set_option maxRecDepth 16384
private abbrev test := OriginalAxiomCodeTest.test false

/-- Slots are omega, zero, old free scope, bound successor, new free scope,
opened body, abstracted body, existential sentence, and falsum. -/
def input {m} (v : Fin 9 → Fin m) : Formula m := (omega (v 0)).conj ((empty (v 1)).conj
  ((abstracted (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).conj
    ((singleCode 10 (v 0) (v 6) (v 7)).conj (PureQuotationSyntax.formula
      (.falsum : PureSyntaxQuotation.Fm [] []) (v 0) (v 8)))))

private theorem input_move {m l} (v : Fin 9 → Fin m) (r : Fin m → Fin l) :
    (input v).rename r = input (r ∘ v) := by
  simp only [input,Formula.rename,omega_rename,empty_rename,abstracted_rename,singleCode_rename,
    PureQuotationSyntax.formula_rename,Function.comp_def]

private structure Facts {m} (Γ : Context m) (v : Fin 9 → Fin m) where
  omega : Derives Γ (OmegaSyntax.omega (v 0))
  zero : Derives Γ (empty (v 1))
  openBody : Derives Γ (abstracted (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
  ex : Derives Γ (singleCode 10 (v 0) (v 6) (v 7))
  env : Derives Γ (SyntaxTopEnvironmentSyntax.abstractInput (v 0) (v 1) (v 2) (v 3) (v 4))
  openType : Derives Γ (formulaCode (v 0) (v 5) (v 1) (v 4))
  boundType : Derives Γ (formulaCode (v 0) (v 6) (v 3) (v 2))
  exType : Derives Γ (formulaCode (v 0) (v 7) (v 1) (v 2))
  falseOld : Derives Γ (formulaCode (v 0) (v 8) (v 1) (v 2))
  falseBound : Derives Γ (formulaCode (v 0) (v 8) (v 3) (v 2))
  falseNew : Derives Γ (formulaCode (v 0) (v 8) (v 1) (v 4))
  falseAbs : Derives Γ (abstracted (v 0) (v 1) (v 2) (v 3) (v 4) (v 8) (v 8))

private theorem facts {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 9 → Fin m)
    (data : Derives Γ (input v)) : Facts Γ v := by
  have ow := Derives.conjL data
  have ez := Derives.conjL (.conjR data)
  have body := Derives.conjL (.conjR (.conjR data))
  have ex := Derives.conjL (.conjR (.conjR (.conjR data)))
  have q := Derives.conjR (.conjR (.conjR (.conjR data)))
  have env := SyntaxTopFormulaTyping.abstract_environment _ _ _ _ _ _ _ body
  have s := SyntaxTopFormulaTyping.abstract_source_type zf _ _ _ _ _ _ _ ow body
  have t := SyntaxTopFormulaTyping.abstract_target_type _ _ _ _ _ _ _ body
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] _ _ Fin.elim0 ow (.eqRefl _) q
  have falseType (a b : Fin m) (ctx : Derives Γ (SyntaxTermSyntax.contexts (v 0) a b)) :=
    Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false (v 0) a b (v 8) ow head)) ctx
  have fn := falseType _ _ (.conjR (FormulaCodeProperties.guards _ _ _ _ s))
  exact ⟨ow,ez,body,ex,env,s,t,
    .impE (.conjR (FormulaCodeKnownLogical.quantified_iff zf false _ _ _ _ _ _ ow ex (.conjL (.conjR env))))
      (.conjI (.conjL env) t),falseType _ _ (.conjL env),
    falseType _ _ (.conjR (FormulaCodeProperties.guards _ _ _ _ t)),fn,
    .impE (.conjR (SyntaxTopFormulaLogicalEndpoints.abstract_nullary_iff zf false _ _ _ _ _ _ _ ow
      (.conjI env fn) head)) (.eqRefl _)⟩

private theorem imp_type {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a b x y q : Fin m)
    (ow : Derives Γ (omega w)) (tx : Derives Γ (formulaCode w x a b)) (ty : Derives Γ (formulaCode w y a b))
    (code : Derives Γ (binaryCode 2 w x y q)) : Derives Γ (formulaCode w q a b) :=
  .impE (.conjR (FormulaCodeKnownLogical.binary2_iff zf w a b x y q ow code))
    (.conjI (.conjR (FormulaCodeProperties.guards w x a b tx)) (.conjI tx ty))

private abbrev refuted {m} (v : Fin 9 → Fin m) := implication test (v 0) (v 1) (v 2) (v 7) (v 8)

private theorem eliminate_all {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 9 → Fin m)
    (branch all : Fin m) (data : Derives Γ (input v))
    (arr : Derives Γ (binaryCode 2 (v 0) (v 6) (v 8) branch))
    (univ : Derives Γ (singleCode 9 (v 0) branch all))
    (proof : Derives Γ (proved test (v 0) (v 1) (v 2) all)) : Derives Γ (refuted v) := by
  have h := facts zf v data
  have branchType := imp_type zf _ _ _ _ _ _ h.omega h.boundType h.falseBound arr
  have allType := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff zf true _ _ _ _ _ _ h.omega
    univ (.conjL (.conjR h.env)))) (.conjI (.conjL h.env) branchType)
  refine HenkinConditions.with_binary zf 2 _ _ _ _ _ h.omega h.exType h.falseOld _ ?_
  intro l Δ r cons zf₁ move hc
  let v₁ := r ∘ v
  have d₁ := of_eq (input_move v r) (move data)
  have k := facts zf₁ v₁ d₁
  have ty := imp_type zf₁ _ _ _ _ _ _ k.omega k.exType k.falseOld hc
  have ta := of_eq (formulaCode_rename _ _ _ _ r) (move allType)
  have step : Derives Δ (proved test (v₁ 0) (v₁ 1) (v₁ 2) cons) := by
    refine HenkinConditions.with_binary zf₁ 2 _ _ _ _ _ k.omega ta ty _ ?_
    intro j Ξ s ax zf₂ lift axiomCode
    have p := facts zf₂ (s ∘ v₁) (of_eq (input_move v₁ s) (lift d₁))
    have ar := of_eq (binaryCode_rename _ _ _ _ _ s) (lift (of_eq (binaryCode_rename _ _ _ _ _ r) (move arr)))
    have ua := of_eq (singleCode_rename _ _ _ _ s) (lift (of_eq (singleCode_rename _ _ _ _ r) (move univ)))
    have hax := InternalProofTemplates.exists_elimination_axiom zf₂ test _ _ _ _ _ _ _ _ _ _ _ _ _
      p.omega p.zero p.openBody p.falseOld p.falseBound ar ua p.ex
      (of_eq (binaryCode_rename _ _ _ _ _ s) (lift hc)) axiomCode
    rw [proved_rename]
    exact InternalProofConjunction.modus_ponens zf₂ test _ _ _ _ _ _ p.omega p.zero
      (of_eq (formulaCode_rename _ _ _ _ s) (lift ta)) (of_eq (formulaCode_rename _ _ _ _ s) (lift ty))
      axiomCode (of_eq (proved_rename test _ _ _ _ s)
        (lift (of_eq (proved_rename test _ _ _ _ r) (move proof)))) hax
  rw [implication_rename]
  apply Derives.exI cons
  exact of_eq (by simp only [Formula.instantiate,Formula.rename,SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map,proved_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq] <;> rfl) (.conjI hc step)

private theorem from_open_refutation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 9 → Fin m)
    (openImp : Fin m) (data : Derives Γ (input v))
    (code : Derives Γ (binaryCode 2 (v 0) (v 5) (v 8) openImp))
    (proof : Derives Γ (proved test (v 0) (v 1) (v 4) openImp)) : Derives Γ (refuted v) := by
  have h := facts zf v data
  refine HenkinConditions.with_binary zf 2 _ _ _ _ _ h.omega h.boundType h.falseBound _ ?_
  intro l Δ r branch zf₁ move hb
  let v₁ := r ∘ v
  have d₁ := of_eq (input_move v r) (move data)
  have p := facts zf₁ v₁ d₁
  have hc := of_eq (binaryCode_rename _ _ _ _ _ r) (move code)
  have source := imp_type zf₁ _ _ _ _ _ _ p.omega p.openType p.falseNew hc
  have abstract := Derives.impE (.conjR (SyntaxTopFormulaLogicalEndpoints.abstract_binary_iff zf₁ 2
    _ _ _ _ _ _ _ _ _ _ _ p.omega (.conjI p.env source) hc hb)) (.conjI p.openBody p.falseAbs)
  have univ := InternalProofUniversal.generalize zf₁ test _ _ _ _ _ _ _ p.omega p.zero abstract
    (of_eq (proved_rename test _ _ _ _ r) (move proof))
  rw [implication_rename]
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s t => (singleCode 9 (s (v₁ 0)) (s branch) (t 0)).conj
    (proved test (s (v₁ 0)) (s (v₁ 1)) (s (v₁ 2)) (t 0))) univ (refuted v₁) ?_
  intro j Ξ s t zf₂ lift both
  rw [implication_rename]
  exact eliminate_all zf₂ (s ∘ v₁) _ _ (of_eq (input_move v₁ s) (lift d₁))
    (of_eq (binaryCode_rename _ _ _ _ _ s) (lift hb)) (.conjL both) (.conjR both)

theorem preserve {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 9 → Fin m)
    (data : Derives Γ (input v))
    (good : Derives Γ (HenkinConditions.consistent (v 0) (v 1) (v 2) (v 7) (v 8))) :
    Derives Γ (HenkinConditions.consistent (v 0) (v 1) (v 4) (v 5) (v 8)) := by
  let H := implication test (v 0) (v 1) (v 4) (v 5) (v 8)
  apply Derives.impI
  apply Derives.impE (add good H)
  refine NativeProofQuotation.eliminate_objects (ZFContext.add zf H) 1 (fun r t =>
    (binaryCode 2 (r (v 0)) (r (v 5)) (r (v 8)) (t 0)).conj
      (proved test (r (v 0)) (r (v 1)) (r (v 4)) (t 0))) (.hyp (Or.inl rfl)) (refuted v) ?_
  intro l Δ r t zf₁ move both
  rw [implication_rename]
  exact from_open_refutation zf₁ (r ∘ v) _ (of_eq (input_move v r) (move (add data H))) (.conjL both) (.conjR both)

def sentence : Sentence := ((input (id : Fin 9 → Fin 9)).imp
  ((HenkinConditions.consistent 0 1 2 7 8).imp (HenkinConditions.consistent 0 1 4 5 8))).close

theorem kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence sentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact preserve (ZFContext.add (ZFContext.add (ZFContext.source_ZF _) _) _) id
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

open HornBinderSyntax (existsMany old slot)

/-- Record the exact weakening and substitution at the fresh free variable.
This retains the syntax needed to compare later evaluations at that variable. -/
def openingAt {m} (w z b body F : Fin m) (v : Fin 5 → Fin m) : Formula m :=
  (ForcingFreshOpeningInverse.input w z b (v 0) (v 1) (v 2) body (v 3) (v 4)).conj
    ((abstracted w z b (v 0) (v 1) (v 4) body).conj
      ((formulaCode w (v 4) z (v 1)).conj (HenkinConditions.consistent w z (v 1) (v 4) F)))

private theorem opening_move {m l} (w z b body F : Fin m) (v : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (openingAt w z b body F v).rename r = openingAt (r w) (r z) (r b) (r body) (r F) (r ∘ v) := by
  simp only [openingAt,Formula.rename,ForcingFreshOpeningInverse.input_rename,abstracted_rename,
    formulaCode_rename,HenkinConditions.consistent_rename,Function.comp_def]

def opened {m} (w z b body F : Fin m) := existsMany 5
  (openingAt (old 5 w) (old 5 z) (old 5 b) (old 5 body) (old 5 F) (slot 5))

private theorem opened_move {m l} (w z b body F : Fin m) (r : Fin m → Fin l) :
    (opened w z b body F).rename r = opened (r w) (r z) (r b) (r body) (r F) := by
  simp only [opened,HornBinderSyntax.existsMany_rename,opening_move,HornBinderSyntax.lift_old,
    Function.comp_def,HornBinderSyntax.lift_slot]

private theorem pack {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b body ex F A B t U V : Fin m) (h : Derives Γ (ForcingFreshOpeningInverse.input w z b A B t body U V))
    (head : Derives Γ (singleCode 10 w body ex))
    (q : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (consistent : Derives Γ (HenkinConditions.consistent w z b ex F)) : Derives Γ (opened w z b body F) := by
  have abs := ForcingFreshOpeningInverse.derive zf _ _ _ _ _ _ _ _ _ h
  let v : Fin 9 → Fin m := Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases A (Fin.cases B
    (Fin.cases V (Fin.cases body (Fin.cases ex (Fin.cases F Fin.elim0))))))))
  let u : Fin 5 → Fin m := Fin.cases A (Fin.cases B (Fin.cases t (Fin.cases U (Fin.cases V Fin.elim0))))
  have row : Derives Γ (input v) := .conjI (.conjL h) (.conjI (.conjL (.conjR h)) (.conjI abs (.conjI head q)))
  have p : Derives Γ (openingAt w z b body F u) :=
    .conjI h (.conjI abs (.conjI (facts zf v row).openType (preserve zf v row consistent)))
  apply HornBinderRules.intro_many 5 _ u
  exact of_eq (by simp only [opening_move,HornBinderSyntax.assign_old,Function.comp_def,HornBinderSyntax.assign_slot]) p

/-- For *every* consistent, well-scoped existential diagram, construct the
fresh variable, weakened body and opened formula internally. -/
theorem open_exists {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b body ex F : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (ty : Derives Γ (formulaCode w ex z b))
    (head : Derives Γ (singleCode 10 w body ex))
    (q : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (consistent : Derives Γ (HenkinConditions.consistent w z b ex F)) : Derives Γ (opened w z b body F) := by
  refine ForcingExistentialTransfer.with_fresh_term zf w z b ow ez
    (.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ ty))) _ ?_
  intro l Δ r A B t zf₁ move ha hb fresh term
  have ow₁ := of_eq (omega_rename _ r) (move ow)
  have node := of_eq (singleCode_rename _ _ _ _ r) (move head)
  have typed := of_eq (formulaCode_rename _ _ _ _ r) (move ty)
  have bodyType := Derives.conjR (.impE (.conjL (FormulaCodeKnownLogical.quantified_iff zf₁ false
    _ _ _ _ _ _ ow₁ node ha)) typed)
  have weak := SyntaxWeakenFreeOutput.exists_output zf₁ (r w) A (r b) B (r body) ow₁ (.conjI bodyType hb)
  rw [opened_move]
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s vs =>
    SyntaxWeakenFreeSyntax.weakened (s (r w)) (s A) (s (r b)) (s B) (s (r body)) (vs 0)) weak _ ?_
  intro k Ξ s vs zf₂ lift raised
  let σ := s ∘ r
  have pass {p : Formula m} (x : Derives Γ p) : Derives Ξ (p.rename σ) := of_eq (rename_comp p r s) (lift (move x))
  have ow₂ := of_eq (omega_rename _ σ) (pass ow)
  have term₂ := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (lift term)
  have ha₂ := of_eq (successor_rename _ _ s) (lift ha)
  have ins := SyntaxTopFormulaExistence.instantiate_exists zf₂ (σ w) (σ z) (s B) (s A) (s t) (vs 0) ow₂
    (.conjI (.conjI term₂ ha₂) (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ raised))
  rw [opened_move]
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun e xs =>
    SyntaxTopFormulaSyntax.instantiated (e (σ w)) (e (σ z)) (e (s B)) (e (s A)) (e (s t)) (e (vs 0)) (xs 0)) ins _ ?_
  intro j Θ e xs zf₃ transport sub
  let ρ := e ∘ σ
  have get {p : Formula m} (x : Derives Γ p) : Derives Θ (p.rename ρ) := of_eq (rename_comp p σ e) (transport (pass x))
  rw [opened_move]
  apply pack zf₃ (ρ w) (ρ z) (ρ b) (ρ body) (ρ ex) (ρ F) (e (s A)) (e (s B)) (e (s t)) (e (vs 0)) (xs 0)
  · exact .conjI (of_eq (omega_rename _ ρ) (get ow)) (.conjI (of_eq (empty_rename _ ρ) (get ez))
      (.conjI (of_eq (successor_rename _ _ e) (transport ha₂))
        (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e)
          (transport (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (lift fresh))))
          (.conjI (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (transport raised)) sub))))
  · exact of_eq (singleCode_rename _ _ _ _ ρ) (get head)
  · exact of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (get q)
  · exact of_eq (HenkinConditions.consistent_rename _ _ _ _ _ ρ) (get consistent)

def existenceSentence : Sentence := ((omega (0 : Fin 6)).imp ((empty 1).imp ((formulaCode 0 4 1 2).imp
  ((singleCode 10 0 3 4).imp ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 5).imp
    ((HenkinConditions.consistent 0 1 2 4 5).imp (opened 0 1 2 3 5))))))).close

theorem exists_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence existenceSentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  exact open_exists (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inr (Or.inr (Or.inl rfl))))
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

/-- At a state which proves an existential, retain its entire old diagram
after the fresh variable is added. The new condition proves both projections. -/
def overAt {m} (w z b D body F : Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (openingAt w z b body F (fun i => v (i.castAdd 2))).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b (v 1) D (v 5)).conj
      (HenkinConditions.positiveAt w z (v 1) (v 5) (v 4) F (v 6)))

theorem over_move {m l} (w z b D body F : Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (overAt w z b D body F v).rename r = overAt (r w) (r z) (r b) (r D) (r body) (r F) (r ∘ v) := by
  simp only [overAt,Formula.rename,opening_move,SyntaxWeakenFreeSyntax.weakened_rename,HenkinConditions.positiveAt,
    binaryCode_rename,formulaCode_rename,HenkinConditions.consistent_rename,implication_rename,Function.comp_def]

def extension {m} (w z b D body F : Fin m) := existsMany 7
  (overAt (old 7 w) (old 7 z) (old 7 b) (old 7 D) (old 7 body) (old 7 F) (slot 7))

theorem extension_move {m l} (w z b D body F : Fin m) (r : Fin m → Fin l) :
    (extension w z b D body F).rename r = extension (r w) (r z) (r b) (r D) (r body) (r F) := by
  simp only [extension,HornBinderSyntax.existsMany_rename,over_move,HornBinderSyntax.lift_old,
    Function.comp_def,HornBinderSyntax.lift_slot]

private theorem extend_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D body ex F : Fin m)
    (v : Fin 5 → Fin m) (W N : Fin m) (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z))
    (dt : Derives Γ (formulaCode w D z b)) (head : Derives Γ (singleCode 10 w body ex))
    (q : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (oldGood : Derives Γ (HenkinConditions.consistent w z b D F)) (has : Derives Γ (implication test w z b D ex))
    (opening : Derives Γ (openingAt w z b body F v)) (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b (v 1) D W))
    (combined : Derives Γ (binaryCode 0 w W (v 4) N)) : Derives Γ (extension w z b D body F) := by
  let frame : Fin 9 → Fin m := Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases (v 0) (Fin.cases (v 1)
    (Fin.cases (v 4) (Fin.cases body (Fin.cases ex (Fin.cases F Fin.elim0))))))))
  have row : Derives Γ (input frame) := .conjI ow (.conjI ez (.conjI (.conjL (.conjR opening)) (.conjI head q)))
  have p := facts zf frame row
  have wt := SyntaxWeakenFreeOutput.target_type w z b (v 1) D W weak
  have nt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff zf w z (v 1) W (v 4) N ow combined))
    (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ wt)) (.conjI wt p.openType))
  have newGood : Derives Γ (HenkinConditions.consistent w z (v 1) N F) := by
    let H := implication test w z (v 1) N F
    apply Derives.impI
    apply Derives.impE (add oldGood H)
    exact ForcingDensityGuards.witness_discharge (ZFContext.add zf H)
      w z b (v 0) (v 1) D W (v 4) body ex N F F (add ow H) (add ez H) (add dt H)
      (add weak H) (add p.openBody H) (add head H) (add combined H) (add p.falseOld H)
      (add p.falseBound H) (add p.falseNew H) (add p.falseAbs H) (add has H) (.hyp (Or.inl rfl))
  have pos : Derives Γ (HenkinConditions.positiveAt w z (v 1) W (v 4) F N) := .conjI combined
    (.conjI nt (.conjI newGood (.conjI
      (ForcingRelationGuardProof.project zf test false _ _ _ _ _ _ ow ez wt p.openType nt combined)
      (ForcingRelationGuardProof.project zf test true _ _ _ _ _ _ ow ez wt p.openType nt combined))))
  let xs : Fin 7 → Fin m := Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (v 2) (Fin.cases (v 3)
    (Fin.cases (v 4) (Fin.cases W (Fin.cases N Fin.elim0))))))
  have vv : (fun i : Fin 5 => xs (i.castAdd 2)) = v := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun t => ?_) k
    exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) t
  have all : Derives Γ (overAt w z b D body F xs) := by
    unfold overAt
    rw [vv]
    exact .conjI opening (.conjI weak pos)
  apply HornBinderRules.intro_many 7 _ xs
  exact of_eq (by simp only [over_move,HornBinderSyntax.assign_old,Function.comp_def,HornBinderSyntax.assign_slot]) all

/-- No external named witness or new diagram parameter is an input. -/
theorem extend {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D body ex F : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (et : Derives Γ (formulaCode w ex z b)) (head : Derives Γ (singleCode 10 w body ex))
    (q : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (good : Derives Γ (HenkinConditions.consistent w z b D F)) (has : Derives Γ (implication test w z b D ex)) :
    Derives Γ (extension w z b D body F) := by
  have falseHead := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w F Fin.elim0 ow (.eqRefl _) q
  have ft := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false w z b F ow falseHead))
    (.conjR (FormulaCodeProperties.guards _ _ _ _ dt))
  have exGood : Derives Γ (HenkinConditions.consistent w z b ex F) := by
    let H := implication test w z b ex F
    apply Derives.impI
    exact .impE (add good H) (ForcingRelationGuardProof.chain (ZFContext.add zf H) test w z b D ex F
      (add ow H) (add ez H) (add dt H) (add et H) (add ft H) (add has H) (.hyp (Or.inl rfl)))
  refine NativeProofQuotation.eliminate_objects zf 5 (fun r v => openingAt (r w) (r z) (r b) (r body) (r F) v)
    (open_exists zf w z b body ex F ow ez et head q exGood) _ ?_
  intro l Δ r v zf₁ move opening
  have ow₁ := of_eq (omega_rename _ r) (move ow)
  have env := SyntaxTopFormulaTyping.abstract_environment _ _ _ _ _ _ _ (.conjL (.conjR opening))
  have dt₁ := of_eq (formulaCode_rename _ _ _ _ r) (move dt)
  have weak := SyntaxWeakenFreeOutput.exists_output zf₁ (r w) (r z) (r b) (v 1) (r D) ow₁
    (.conjI dt₁ (.conjR (.conjR env)))
  rw [extension_move]
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s xs =>
    SyntaxWeakenFreeSyntax.weakened (s (r w)) (s (r z)) (s (r b)) (s (v 1)) (s (r D)) (xs 0)) weak _ ?_
  intro k Ξ s xs zf₂ lift raised
  let σ := s ∘ r
  have pass {p : Formula m} (x : Derives Γ p) : Derives Ξ (p.rename σ) := of_eq (rename_comp p r s) (lift (move x))
  have wt := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ raised
  have o₂ := of_eq (opening_move _ _ _ _ _ _ s) (lift opening)
  have ot := Derives.conjL (.conjR (.conjR o₂))
  rw [extension_move]
  refine HenkinConditions.with_binary zf₂ 0 _ _ _ _ _ (of_eq (omega_rename _ σ) (pass ow)) wt ot _ ?_
  intro j Θ e new zf₃ tr pair
  let ρ := e ∘ σ
  have get {p : Formula m} (x : Derives Γ p) : Derives Θ (p.rename ρ) := of_eq (rename_comp p σ e) (tr (pass x))
  rw [extension_move]
  exact extend_at zf₃ (ρ w) (ρ z) (ρ b) (ρ D) (ρ body) (ρ ex) (ρ F) (e ∘ s ∘ v) _ _
    (of_eq (omega_rename _ ρ) (get ow)) (of_eq (empty_rename _ ρ) (get ez))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (get dt)) (of_eq (singleCode_rename _ _ _ _ ρ) (get head))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (get q))
    (of_eq (HenkinConditions.consistent_rename _ _ _ _ _ ρ) (get good))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (get has))
    (of_eq (opening_move _ _ _ _ _ _ e) (tr o₂)) (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (tr raised)) pair

def guardedSentence : Sentence := ((omega (0 : Fin 7)).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp
  ((formulaCode 0 5 1 2).imp ((singleCode 10 0 4 5).imp
    ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 6).imp
    ((HenkinConditions.consistent 0 1 2 3 6).imp ((implication test 0 1 2 3 5).imp
    (extension 0 1 2 3 4 6))))))))).close

theorem extension_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence guardedSentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  apply extend (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6
  all_goals apply Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

/-- A single existential request either has an original refutation under D,
or produces a consistent extension carrying both D and the fresh witness. -/
def request {m} (w z b D body ex F : Fin m) : Formula m :=
  (InternalProofCurry.result test w z b D ex F).disj (Formula.ex
    ((HenkinConditions.positiveAt w.castSucc z.castSucc b.castSucc D.castSucc ex.castSucc F.castSucc (Fin.last m)).conj
      (extension w.castSucc z.castSucc b.castSucc (Fin.last m) body.castSucc F.castSucc)))

theorem decide_exists {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D body ex F : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (et : Derives Γ (formulaCode w ex z b)) (head : Derives Γ (singleCode 10 w body ex))
    (q : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F)) :
    Derives Γ (request w z b D body ex F) := by
  have falseHead := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w F Fin.elim0 ow (.eqRefl _) q
  have ft := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false w z b F ow falseHead))
    (.conjR (FormulaCodeProperties.guards _ _ _ _ dt))
  apply Derives.disjE (HenkinConditions.decide_formula zf w z b D ex F ow ez dt et ft)
  · let p := Formula.ex (HenkinConditions.positiveAt w.castSucc z.castSucc b.castSucc D.castSucc ex.castSucc F.castSucc (Fin.last m))
    apply Derives.disjR
    refine NativeProofQuotation.eliminate_objects (ZFContext.add zf p) 1 (fun r xs =>
      HenkinConditions.positiveAt (r w) (r z) (r b) (r D) (r ex) (r F) (xs 0)) (.hyp (Or.inl rfl)) _ ?_
    intro l Δ r xs zf₁ move pos
    have posT := Derives.conjL (.conjR pos)
    have good := Derives.conjL (.conjR (.conjR pos))
    have has := Derives.conjR (.conjR (.conjR (.conjR pos)))
    have out := extend zf₁ (r w) (r z) (r b) (xs 0) (r body) (r ex) (r F)
      (of_eq (omega_rename _ r) (move (add ow p))) (of_eq (empty_rename _ r) (move (add ez p))) posT
      (of_eq (formulaCode_rename _ _ _ _ r) (move (add et p))) (of_eq (singleCode_rename _ _ _ _ r) (move (add head p)))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move (add q p))) good has
    apply Derives.exI (xs 0)
    exact of_eq (by simp only [Formula.instantiate,Formula.rename,HenkinConditions.positiveAt,binaryCode_rename,formulaCode_rename,HenkinConditions.consistent_rename,implication_rename,extension_move,
      Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]) (.conjI pos out)
  · exact .disjL (.hyp (Or.inl rfl))

def requestSentence : Sentence := ((omega (0 : Fin 7)).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp
  ((formulaCode 0 5 1 2).imp ((singleCode 10 0 4 5).imp
    ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 6).imp
    (request 0 1 2 3 4 5 6))))))).close

theorem request_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence requestSentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  apply decide_exists (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6
  all_goals apply Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

end PPAC.Migration.HenkinWitness
