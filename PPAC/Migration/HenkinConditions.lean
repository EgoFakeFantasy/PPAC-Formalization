import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.InternalProofCurry
import PPAC.Migration.ForcingRelationGuardProof

namespace PPAC.Migration.HenkinConditions
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open InternalProofConjunction (proved proved_rename)
open InternalProofBackground (implication implication_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
set_option maxRecDepth 16384

private abbrev test := OriginalAxiomCodeTest.test false

/-- A finite diagram D is consistent when the original ZF checker has no
proof of D → falsum. The free scope b may be an arbitrary internal number. -/
def consistent {m} (w z b D F : Fin m) := (implication test w z b D F).neg

theorem consistent_rename {m l} (w z b D F : Fin m) (r : Fin m → Fin l) :
    (consistent w z b D F).rename r = consistent (r w) (r z) (r b) (r D) (r F) := by
  simp only [consistent,Formula.neg,Formula.rename,implication_rename]

private theorem at_mp {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (d : Derives Γ (formulaCode w D z b)) (f : Derives Γ (formulaCode w F z b))
    (yes : Derives Γ (proved test w z b D)) (arrow : Derives Γ (implication test w z b D F)) :
    Derives Γ (proved test w z b F) := by
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    (binaryCode 2 (r w) (r D) (r F) (v 0)).conj (proved test (r w) (r z) (r b) (v 0)))
    arrow (proved test w z b F) ?_
  intro l Δ r v zf₁ move row
  exact of_eq (proved_rename test w z b F r).symm
    (InternalProofConjunction.modus_ponens zf₁ test _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw))
      (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move d))
      (of_eq (formulaCode_rename _ _ _ _ r) (move f)) (.conjL row)
      (of_eq (proved_rename test _ _ _ _ r) (move yes)) (.conjR row))

private theorem exclude_local {m} {Γ : Context m} (w : Fin m) (hw : Derives Γ (omega w))
    (conZF : Derives Γ (InternalConsistency.con (m := m) false))
    (bad : Derives Γ (InternalConsistency.inconsistentAt false w)) : Derives Γ .bot := by
  apply Derives.impE conZF
  apply Derives.exI w
  exact of_eq (by simp only [Formula.instantiate,InternalConsistency.inconsistentAt,InternalConsistency.contradiction,
    Formula.rename,omega_rename,PureQuotationSyntax.formula_rename,ProofTreeEntryFacts.root_rename,
    Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]) (.conjI hw bad)

theorem seed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z T F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (qt : Derives Γ (PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) w T))
    (qf : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (conZF : Derives Γ (InternalConsistency.con (m := m) false)) :
    Derives Γ (consistent w z z T F) := by
  let H := implication test w z z T F
  apply Derives.impI
  have t := NativeProofQuotation.from_open_derives (φ := (.truth : PureSyntaxQuotation.Fm [] [])) zf YesMetaZFC.Logic.FirstOrder.Derives.truth_intro
    w z z T hw hz hz qt
  have tType := PureQuotationFormulaTyping.formula_type zf (.truth : PureSyntaxQuotation.Fm [] []) w z z T hw hz hz qt
  have fType := PureQuotationFormulaTyping.formula_type zf (.falsum : PureSyntaxQuotation.Fm [] []) w z z F hw hz hz qf
  have absurd := at_mp (ZFContext.add zf H) w z z T F (add hw _) (add hz _) (add tType _) (add fType _)
    (add t _) (.hyp (Or.inl rfl))
  exact exclude_local w (add hw _) (add conZF _) (InternalFalseRoot.inconsistent_of_closed false w F
    (add qf _) (InternalFalseRoot.close_empty test w z z F (add hz _) absurd))

theorem with_binary {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4) (w z b x y : Fin m)
    (hw : Derives Γ (omega w)) (tx : Derives Γ (formulaCode w x z b)) (ty : Derives Γ (formulaCode w y z b))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin l), ZFContext.Evidence Δ →
      (∀ {p}, Derives Γ p → Derives Δ (p.rename r)) →
      Derives Δ (binaryCode kind (r w) (r x) (r y) v) → Derives Δ (out.rename r)) : Derives Γ out := by
  have existsNode := SyntaxConstructors.exists_constructor zf 2 (SyntaxLogicalSyntax.binaryTag kind) w
    (SyntaxAtomSyntax.two x y) hw (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ tx))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ ty)) (.eqRefl w)))
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r a =>
    (Formula.mem (a 0) (r w)).conj (binaryCode kind (r w) (r x) (r y) (a 0))) existsNode out ?_
  intro l Δ r a zf₁ move h
  exact use r (a 0) zf₁ move (.conjR h)

def positiveAt {m} (w z b D A F C : Fin m) := (binaryCode 0 w D A C).conj
  ((formulaCode w C z b).conj ((consistent w z b C F).conj
    ((implication test w z b C D).conj (implication test w z b C A))))

theorem pos_move {m l} (w z b D A F C : Fin m) (r : Fin m → Fin l) :
    (positiveAt w z b D A F C).rename r = positiveAt (r w) (r z) (r b) (r D) (r A) (r F) (r C) := by
  simp only [positiveAt,Formula.rename,binaryCode_rename,formulaCode_rename,consistent_rename,implication_rename]

/-- Either extend by D ∧ A with proofs of both projections and preserved
consistency, or retain D with an original proof of D → (A → falsum). -/
def decision {m} (w z b D A F : Fin m) : Formula m :=
  (Formula.ex (positiveAt w.castSucc z.castSucc b.castSucc D.castSucc A.castSucc F.castSucc (Fin.last m))).disj
    (InternalProofCurry.result test w z b D A F)

private theorem decision_move {m l} (w z b D A F : Fin m) (r : Fin m → Fin l) :
    (decision w z b D A F).rename r = decision (r w) (r z) (r b) (r D) (r A) (r F) := by
  simp only [decision,Formula.rename,pos_move,InternalProofCurry.result_rename,Formula.liftRen,
    Fin.lastCases_castSucc,Fin.lastCases_last]

theorem decide_formula {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (d : Derives Γ (formulaCode w D z b)) (a : Derives Γ (formulaCode w A z b))
    (f : Derives Γ (formulaCode w F z b)) : Derives Γ (decision w z b D A F) := by
  refine with_binary zf 0 w z b D A hw d a _ ?_
  intro l Δ r C zf₁ move pair
  rw [decision_move]
  have ow := of_eq (omega_rename _ r) (move hw)
  have ez := of_eq (empty_rename _ r) (move hz)
  have dt := of_eq (formulaCode_rename _ _ _ _ r) (move d)
  have atp := of_eq (formulaCode_rename _ _ _ _ r) (move a)
  have ft := of_eq (formulaCode_rename _ _ _ _ r) (move f)
  have ct := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff zf₁ _ _ _ _ _ _ ow pair))
    (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ dt)) (.conjI dt atp))
  let H := implication test (r w) (r z) (r b) C (r F)
  apply SourcePropositional.by_cases H
  · exact .disjR (InternalProofCurry.from_implication (ZFContext.add zf₁ H) test _ _ _ _ _ _
      (r F) (add ow _) (add ez _) (add dt _) (add atp _) (add ft _) (add pair _) (.hyp (Or.inl rfl)))
  · apply Derives.disjL
    apply Derives.exI C
    have left := ForcingRelationGuardProof.project zf₁ test false _ _ _ _ _ _ ow ez dt atp ct pair
    have right := ForcingRelationGuardProof.project zf₁ test true _ _ _ _ _ _ ow ez dt atp ct pair
    exact of_eq (by simp only [Formula.instantiate,pos_move,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq] <;> rfl)
      (.conjI (add pair _) (.conjI (add ct _) (.conjI (.hyp (Or.inl rfl)) (.conjI (add left _) (add right _)))))

def decisionSentence : Sentence := ((omega (0 : Fin 6)).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp
  ((formulaCode 0 4 1 2).imp ((formulaCode 0 5 1 2).imp (decision 0 1 2 3 4 5)))))).close

theorem decision_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence decisionSentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  exact decide_formula (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

private def startAt {m} (w z T F : Fin m) : Formula m :=
  (PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) w T).conj
    ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F).conj (consistent w z z T F))

private theorem start_move {m l} (w z T F : Fin m) (r : Fin m → Fin l) :
    (startAt w z T F).rename r = startAt (r w) (r z) (r T) (r F) := by
  simp only [startAt,Formula.rename,PureQuotationSyntax.formula_rename,consistent_rename]

open HornBinderSyntax (existsMany old slot)

def initial {m} (w z : Fin m) := existsMany 2 (startAt (old 2 w) (old 2 z) (slot 2 0) (slot 2 1))

private theorem initial_move {m l} (w z : Fin m) (r : Fin m → Fin l) :
    (initial w z).rename r = initial (r w) (r z) := by
  simp only [initial,HornBinderSyntax.existsMany_rename,start_move,HornBinderSyntax.lift_old,HornBinderSyntax.lift_slot]

theorem start {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (conZF : Derives Γ (InternalConsistency.con (m := m) false)) :
    Derives Γ (initial w z) := by
  let trees := SetLanguage.args2 (PureSyntaxQuotation.formulaTree (.truth : PureSyntaxQuotation.Fm [] []))
    (PureSyntaxQuotation.formulaTree (.falsum : PureSyntaxQuotation.Fm [] []))
  refine ProjectCompilerQuotation.eliminate_quotations zf 2 trees w hw _ ?_
  intro l Δ r v zf₁ move qs
  rw [initial_move]
  have qt : Derives Δ (PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) (r w) (v 0)) := qs 0
  have qf : Derives Δ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) (r w) (v 1)) := qs 1
  have localCon : Derives Δ (InternalConsistency.con (m := l) false) := by
    simpa only [InternalConsistency.con,InternalConsistency.inconsistent,InternalConsistency.inconsistentAt,
      InternalConsistency.contradiction,Formula.neg,Formula.rename,omega_rename,PureQuotationSyntax.formula_rename,
      ProofTreeEntryFacts.root_rename,Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last] using move conZF
  have consistentD := seed zf₁ _ _ _ _ (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) qt qf localCon
  apply HornBinderRules.intro_many 2 _ v
  exact of_eq (by simp only [start_move,HornBinderSyntax.assign_old,HornBinderSyntax.assign_slot])
    (show Derives Δ (startAt (r w) (r z) (v 0) (v 1)) from .conjI qt (.conjI qf consistentD))

def startSentence : Sentence := ((InternalConsistency.con (m := 2) false).imp
  ((omega 0).imp ((empty 1).imp (initial 0 1)))).close

theorem start_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence startSentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  exact start (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF _) _) _) _) 0 1
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inr (Or.inl rfl))))

end PPAC.Migration.HenkinConditions
