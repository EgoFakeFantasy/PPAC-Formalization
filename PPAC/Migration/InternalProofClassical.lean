import PPAC.Migration.ForcingExistentialTransfer
import PPAC.Migration.InternalProofTemplates
import PPAC.Migration.InternalProofCurry

/-! Original proof-code combinators shared by forcing density and the
Henkin ground's quantifier truth lemma. -/
namespace PPAC.Migration.InternalProofClassical
open Internal Source SourceLogic SourceAlgebra OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
open ForcingExistentialTransfer (witness_proof_output)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

theorem curry_into {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A C D Y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hD : Derives Γ (formulaCode w D z b))
    (hC : Derives Γ (binaryCode 0 w G A C)) (hY : Derives Γ (binaryCode 2 w A D Y))
    (hp : Derives Γ (implication test w z b C D)) : Derives Γ (implication test w z b G Y) := by
  have hResult := InternalProofCurry.from_implication hZ test w z b G A C D hw hz hG hA hD hC hp
  refine eliminate_objects hZ 1 (fun r x =>
    (binaryCode 2 (r w) (r A) (r D) (x 0)).conj (implication test (r w) (r z) (r b) (r G) (x 0)))
    hResult (implication test w z b G Y) ?_
  intro l Δ r x hZ1 lift h
  have he := SyntaxConstructors.unique hZ1 2 7 (r w) (SyntaxAtomSyntax.two (r A) (r D)) (x 0) (r Y)
    (of_eq (omega_rename _ _) (lift hw)) (.conjL h)
    (of_eq (binaryCode_rename _ _ _ _ _ _) (lift hY))
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (witness_proof_output (r w) (r z) (r b) (r G) (x 0) (r Y) he (.conjR h))

theorem with_coded_binary {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (imp : Bool) (w a f P Q : Fin m)
    (hw : Derives Γ (omega w))
    (hP : Derives Γ (formulaCode w P a f)) (hQ : Derives Γ (formulaCode w Q a f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode (if imp then 2 else 0) (r w) (r P) (r Q) C) →
      Derives Δ (formulaCode (r w) C (r a) (r f)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let tag := SyntaxLogicalSyntax.binaryTag (if imp then 2 else 0)
  let xs := SyntaxAtomSyntax.two P Q
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w P a f hP)
  have hFiber : Derives Γ (FormulaCodeConstructSyntax.typedFiber 2 tag w xs a f) := by
    cases imp
    · exact FormulaCodeConstructors.binary0 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
    · exact FormulaCodeConstructors.binary2 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 tag (r w) (fun i => r (xs i)) (v 0) (r a) (r f)))
    (FormulaCodeConstruct.exists_of_fiber 2 tag w xs a f hFiber) out ?_
  intro l Δ r v hZ1 lift hv
  exact use r (v 0) hZ1 lift
    (of_eq (congrArg (fun args => SyntaxNodeSyntax.constructor 2 tag (r w) args (v 0))
      (SyntaxAtomSyntax.two_map P Q r)) (.conjL (.conjR hv))) (.conjR (.conjR hv))

open HornExprSyntax
open YesMetaZFC.Automation
open ObjectTreeTemplate (Template)

def atomTemplate : Template 2 := .hole 1
private def negTemplate : Template 2 := .unary 4 atomTemplate
def botTemplate : Template 2 := .leaf 0

private theorem binary_template_graph {m} {Γ : Context m} (P Q : Template 2)
    (w X Y I : Fin m) (env : Fin 2 → Fin m)
    (hX : Derives Γ (graph P.expr w env X)) (hY : Derives Γ (graph Q.expr w env Y))
    (hI : Derives Γ (binaryCode 2 w X Y I)) :
    Derives Γ (graph (Template.binary 7 P Q).expr w env I) := by
  let es : Fin 2 → ObjectHorn.Expr 2 := Fin.cases P.expr (fun _ => Q.expr)
  change Derives Γ (graph (ObjectHorn.Expr.node (.literal 7) (List.ofFn es)) w env I)
  exact HornExprForest.constructor_graph 2 7 es w I env (SyntaxAtomSyntax.two X Y)
    (fun i => Fin.cases hX (fun j => Fin.cases hY (fun e => Fin.elim0 e) j) i) hI

-- Only the original unary propositional axioms are used here. The single
-- hole can be any actual internal formula code in the current scope.
theorem unary_axiom_implication {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (tag : Nat) (P Q : Template 2)
    (hAdmissible : InternalProofTemplates.admissible (.binary 7 P Q))
    (hActual : ObjectLogicalAxiom.prop tag 1 (Template.binary 7 P Q).expr ∈ ObjectLogicalAxiom.shapes)
    (hNoScope : 0 ∉ (Template.binary 7 P Q).expr.variables)
    (w z b A L R : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b))
    (hL : Derives Γ (formulaCode w L z b)) (hR : Derives Γ (formulaCode w R z b))
    (gL : Derives Γ (graph P.expr w (SetLanguage.args2 b A) L))
    (gR : Derives Γ (graph Q.expr w (SetLanguage.args2 b A) R)) :
    Derives Γ (implication test w z b L R) := by
  refine with_coded_binary hZ true w z b L R hw hL hR _ ?_
  intro l Δ r I hZ1 lift hI _
  let env := SetLanguage.args2 (r b) (r A)
  have hA1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hA)
  have guards := FormulaCodeProperties.guards (r w) (r A) (r z) (r b) hA1
  have hn : Derives Δ (environmentNat 2 (r w) env) :=
    .conjI (.conjR (.conjR guards)) (.conjI (.conjL guards) HornRuleSyntax.truth_proved)
  have hTypes : Derives Δ (LogicalStaticQueries.types 1 false (r w) (r z) env) :=
    .conjI hA1 HornRuleSyntax.truth_proved
  have hs : ∀ i, i ∈ (Template.binary 7 P Q).expr.variables →
      Derives Δ (formulaCode (r w) (env i) (r z) (env 0)) := by
    intro i
    exact Fin.cases (fun h => False.elim (hNoScope h)) (fun j => Fin.cases (fun _ => hA1) (fun e => Fin.elim0 e) j) i
  have gL1 : Derives Δ (graph P.expr (r w) env (r L)) :=
    of_eq (by simp only [graph_rename, ProjectionTraceSyntax.args2_map, env]) (lift gL)
  have gR1 : Derives Δ (graph Q.expr (r w) env (r R)) :=
    of_eq (by simp only [graph_rename, ProjectionTraceSyntax.args2_map, env]) (lift gR)
  have hp := InternalProofTemplates.template_axiom hZ1 test tag (.binary 7 P Q) hAdmissible hActual
    (r w) (r z) I env (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (.conjR guards) hn hTypes hs (binary_template_graph P Q (r w) (r L) (r R) I env gL1 gR1 hI)
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  apply Derives.exI I
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI hI hp : Derives Δ ((binaryCode 2 (r w) (r L) (r R) I).conj
      (InternalProofConjunction.proved test (r w) (r z) (r b) I)))

private theorem classical_axiom_at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A N NA : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b)) (hNA : Derives Γ (formulaCode w NA z b))
    (hNeg : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w A N))
    (hNAc : Derives Γ (binaryCode 2 w N A NA)) :
    Derives Γ (implication test w z b NA A) := by
  let env := SetLanguage.args2 b A
  have gA : Derives Γ (graph atomTemplate.expr w env A) :=
    .conjI (.conjL (FormulaCodeProperties.guards w A z b hA)) (.eqRefl A)
  have gN : Derives Γ (graph negTemplate.expr w env N) :=
    HornExprForest.constructor_graph 1 4 (fun _ => atomTemplate.expr) w N env (fun _ => A) (fun _ => gA) hNeg
  exact unary_axiom_implication hZ 4 (.binary 7 negTemplate atomTemplate) atomTemplate
    (by simp [InternalProofTemplates.admissible, atomTemplate, negTemplate])
    (by change ObjectLogicalAxiom.rule4 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A NA A hw hz hA hNA hA
    (binary_template_graph negTemplate atomTemplate w N A NA env gN gA hNAc) gA

private theorem double_negation_at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot Reject Double N NB : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hN : Derives Γ (formulaCode w N z b)) (hNB : Derives Γ (formulaCode w NB z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hNeg : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w A N))
    (hNBc : Derives Γ (binaryCode 2 w N Bot NB))
    (hRc : Derives Γ (binaryCode 2 w A Bot Reject))
    (hDc : Derives Γ (binaryCode 2 w Reject Bot Double))
    (pDouble : Derives Γ (implication test w z b G Double)) :
    Derives Γ (implication test w z b G A) := by
  let env := SetLanguage.args2 b A
  have guards := FormulaCodeProperties.guards w A z b hA
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot)) (.conjR guards)
  have hR := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b A Bot Reject hw hRc))
    (.conjI (.conjR guards) (.conjI hA hBotT))
  have hD := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b Reject Bot Double hw hDc))
    (.conjI (.conjR guards) (.conjI hR hBotT))
  have gA : Derives Γ (graph atomTemplate.expr w env A) := .conjI (.conjL guards) (.eqRefl A)
  have gN : Derives Γ (graph negTemplate.expr w env N) :=
    HornExprForest.constructor_graph 1 4 (fun _ => atomTemplate.expr) w N env (fun _ => A) (fun _ => gA) hNeg
  have gBot : Derives Γ (graph botTemplate.expr w env Bot) :=
    HornExprForest.constructor_graph 0 0 Fin.elim0 w Bot env Fin.elim0 (fun i => Fin.elim0 i) hBot
  have pBotA := unary_axiom_implication hZ 8 botTemplate atomTemplate
    (by simp [InternalProofTemplates.admissible, atomTemplate, botTemplate])
    (by change ObjectLogicalAxiom.rule8 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A Bot A hw hz hA hBotT hA gBot gA
  have pANB := unary_axiom_implication hZ 10 atomTemplate (.binary 7 negTemplate botTemplate)
    (by simp [InternalProofTemplates.admissible, atomTemplate, negTemplate, botTemplate])
    (by change ObjectLogicalAxiom.rule10 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A A NB hw hz hA hA hNB gA
    (binary_template_graph negTemplate botTemplate w N Bot NB env gN gBot hNBc)
  -- Exchange the two hypotheses of rule 10 by projecting from N AND A.
  have pNR : Derives Γ (implication test w z b N Reject) := by
    refine with_coded_binary hZ false w z b N A hw hN hA _ ?_
    intro l Δ r C hZ1 lift hC hCt
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hz1 := of_eq (empty_rename _ r) (lift hz)
    have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :
        Derives Δ (formulaCode (r w) (r F) (r z) (r b)) :=
      of_eq (formulaCode_rename _ _ _ _ r) (lift h)
    have pN := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r b)
      (r N) (r A) C hw1 hz1 (typed hN) (typed hA) hCt hC
    have pA := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r b)
      (r N) (r A) C hw1 hz1 (typed hN) (typed hA) hCt hC
    have pNB := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) C (r A) (r NB)
      hw1 hz1 hCt (typed hA) (typed hNB) pA (of_eq (implication_rename test _ _ _ _ _ r) (lift pANB))
    have pBot := ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r b) C (r N) (r Bot) (r NB)
      hw1 hz1 hCt (typed hN) (typed hBotT) (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hNBc)) pN pNB
    exact of_eq (implication_rename test _ _ _ _ _ r).symm
      (curry_into hZ1 (r w) (r z) (r b) (r N) (r A) C (r Bot) (r Reject) hw1 hz1
        (typed hN) (typed hA) (typed hBotT) hC (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hRc)) pBot)
  refine with_coded_binary hZ false w z b G N hw hG hN _ ?_
  intro l Δ r H hZ1 lift hH hHt
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :
      Derives Δ (formulaCode (r w) (r F) (r z) (r b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have pG := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r b)
    (r G) (r N) H hw1 hz1 (typed hG) (typed hN) hHt hH
  have pN := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r b)
    (r G) (r N) H hw1 hz1 (typed hG) (typed hN) hHt hH
  have pDH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r G) (r Double)
    hw1 hz1 hHt (typed hG) (typed hD) pG (of_eq (implication_rename test _ _ _ _ _ r) (lift pDouble))
  have pRH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r N) (r Reject)
    hw1 hz1 hHt (typed hN) (typed hR) pN (of_eq (implication_rename test _ _ _ _ _ r) (lift pNR))
  have pBH := ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r b) H (r Reject) (r Bot) (r Double)
    hw1 hz1 hHt (typed hR) (typed hBotT) (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hDc)) pRH pDH
  have pAH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r Bot) (r A)
    hw1 hz1 hHt (typed hBotT) (typed hA) pBH (of_eq (implication_rename test _ _ _ _ _ r) (lift pBotA))
  have pCurry := InternalProofCurry.from_implication hZ1 test (r w) (r z) (r b) (r G) (r N) H (r A)
    hw1 hz1 (typed hG) (typed hN) (typed hA) hH pAH
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  refine eliminate_objects hZ1 1 (fun s y => (binaryCode 2 (s (r w)) (s (r N)) (s (r A)) (y 0)).conj
    (implication test (s (r w)) (s (r z)) (s (r b)) (s (r G)) (y 0))) pCurry _ ?_
  intro l1 Δ1 s y hZ2 move hy
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hA2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hA)
  have hN2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hN)
  have hNA := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ2 (e w) (e z) (e b)
    (e N) (e A) (y 0) hw2 (.conjL hy)))
    (.conjI (.conjR (FormulaCodeProperties.guards (e w) (e A) (e z) (e b) hA2)) (.conjI hN2 hA2))
  have pClassical := classical_axiom_at_codes hZ2 (e w) (e z) (e b) (e A) (e N) (y 0) hw2 hz2 hA2 hNA
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e) (carry hNeg)) (.conjL hy)
  exact of_eq (implication_rename test _ _ _ _ _ s).symm
    (ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e b) (e G) (y 0) (e A) hw2 hz2
      (of_eq (formulaCode_rename _ _ _ _ e) (carry hG)) hNA hA2 (.conjR hy) pClassical)

-- Actual native negation is generated from the same code A, with original
-- rules 10, 8 and 4 connecting it to the source implication-to-falsum form.
theorem eliminate_coded_double_negation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot Reject Double : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hRc : Derives Γ (binaryCode 2 w A Bot Reject))
    (hDc : Derives Γ (binaryCode 2 w Reject Bot Double))
    (pDouble : Derives Γ (implication test w z b G Double)) :
    Derives Γ (implication test w z b G A) := by
  have ctx := Derives.conjR (FormulaCodeProperties.guards w A z b hA)
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot)) ctx
  have he := FormulaCodeConstruct.exists_of_fiber 1 4 w (fun _ => A) z b
    (FormulaCodeConstructors.negation hZ w z b A hw (.conjI ctx hA))
  let out := implication test w z b G A
  refine eliminate_objects hZ 1 (fun r y => (Formula.mem (y 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 1 4 (r w) (fun _ => r A) (y 0) (r z) (r b))) he out ?_
  intro l Δ r y hZ1 lift hy
  refine with_coded_binary hZ1 true (r w) (r z) (r b) (y 0) (r Bot)
    (of_eq (omega_rename _ r) (lift hw)) (.conjR (.conjR hy))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hBotT)) (out.rename r) ?_
  intro l1 Δ1 s NB hZ2 move hNBc hNB
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (double_negation_at_codes hZ2 (ρ w) (ρ z) (ρ b) (ρ G) (ρ A) (ρ Bot) (ρ Reject) (ρ Double)
      (s (y 0)) NB (of_eq (omega_rename _ ρ) (carry hw)) (of_eq (empty_rename _ ρ) (carry hz))
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hG)) (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hA))
      (of_eq (formulaCode_rename _ _ _ _ s) (move (.conjR (.conjR hy)))) hNB
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move (.conjL (.conjR hy)))) hNBc
      (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry hRc)) (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry hDc))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pDouble)))


-- Use the original conditional proof tree with an extra actual rejection
-- hypothesis, then remove that hypothesis by the same classical rules.
theorem by_coded_contradiction {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Reject H : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 2 (r w) (r A) (r Bot) Reject) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r G)) →
      Derives Δ (implication test (r w) (r z) (r b) H Reject) →
      Derives Δ (implication test (r w) (r z) (r b) H (r Bot))) :
    Derives Γ (implication test w z b G A) := by
  let out := implication test w z b G A
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w A z b hA))
  refine with_coded_binary hZ true w z b A Bot hw hA hBotT out ?_
  intro l Δ r R hZ1 lift hR hRt
  refine with_coded_binary hZ1 false (r w) (r z) (r b) (r G) R
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hG)) hRt (out.rename r) ?_
  intro l1 Δ1 s H hZ2 move hH hHt
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hG2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hG)
  have hB2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hBotT)
  have hR2 := of_eq (formulaCode_rename _ _ _ _ s) (move hRt)
  have hRc2 := of_eq (binaryCode_rename 2 _ _ _ _ s) (move hR)
  have pG := ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e b)
    (e G) (s R) H hw2 hz2 hG2 hR2 hHt hH
  have pR := ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e b)
    (e G) (s R) H hw2 hz2 hG2 hR2 hHt hH
  have pBot := use e (s R) H hZ2 carry hRc2 hHt pG pR
  have pC := InternalProofCurry.from_implication hZ2 test (e w) (e z) (e b) (e G) (s R) H (e Bot)
    hw2 hz2 hG2 hR2 hB2 hH pBot
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  refine eliminate_objects hZ2 1 (fun p x => (binaryCode 2 (p (e w)) (p (s R)) (p (e Bot)) (x 0)).conj
    (implication test (p (e w)) (p (e z)) (p (e b)) (p (e G)) (x 0))) pC _ ?_
  intro l2 Δ2 p x hZ3 move2 hx
  let ρ := p ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e p) (move2 (carry h))
  exact of_eq (implication_rename test _ _ _ _ _ p).symm
    (eliminate_coded_double_negation hZ3 (ρ w) (ρ z) (ρ b) (ρ G) (ρ A) (ρ Bot) (p (s R)) (x 0)
      (of_eq (omega_rename _ ρ) (carry2 hw)) (of_eq (empty_rename _ ρ) (carry2 hz))
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hG)) (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hA))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry2 hBot))
      (of_eq (binaryCode_rename 2 _ _ _ _ p) (move2 hRc2)) (.conjL hx) (.conjR hx))

/-- Given an original proof that rejection of A supplies a counterexample E,
rejection of E implies A in the same scope. Used at the fresh name when
reading a quantifier in the Henkin ground. -/
theorem rejection_of_counterexample {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b A F R E W : Fin m) (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z))
    (ta : Derives Γ (formulaCode w A z b)) (te : Derives Γ (formulaCode w E z b))
    (tf : Derives Γ (SyntaxAtomSyntax.zeroScalar w F)) (tr : Derives Γ (formulaCode w R z b))
    (tw : Derives Γ (formulaCode w W z b)) (hr : Derives Γ (binaryCode 2 w A F R))
    (hw : Derives Γ (binaryCode 2 w E F W)) (introE : Derives Γ (implication test w z b R E)) :
    Derives Γ (implication test w z b W A) := by
  have falseTy := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false w z b F ow tf))
    (.conjR (FormulaCodeProperties.guards w A z b ta))
  apply by_coded_contradiction zf w z b W A F ow ez tw ta tf
  intro l Δ r reject H zf' lift atReject inH toW toReject
  have omega' := of_eq (omega_rename _ r) (lift ow)
  have empty' := of_eq (empty_rename _ r) (lift ez)
  have typed {p : Fin m} (h : Derives Γ (formulaCode w p z b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have same := SyntaxLogicalFields.binary_unique zf' 2 (r w) (r A) (r F) reject (r R) omega' atReject
    (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hr))
  have toR := witness_proof_output (r w) (r z) (r b) H reject (r R) same toReject
  have toE := ForcingRelationGuardProof.chain zf' test (r w) (r z) (r b) H (r R) (r E) omega' empty'
    inH (typed tr) (typed te) toR (of_eq (implication_rename test _ _ _ _ _ r) (lift introE))
  exact ForcingDensityGuards.apply_under_background zf' (r w) (r z) (r b) H (r E) (r F) (r W)
    omega' empty' inH (typed te) (typed falseTy) (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hw)) toE toW

end PPAC.Migration.InternalProofClassical
