import PPAC.Migration.ForcingDensityGuards

/-! OpenAI 1581d4c, the two witnesses in `SymmetricNames.separationTest`
and `separate`. Reuse the original fresh opening, existential introduction
and witness discharge for two different bodies with a shared term table. -/
namespace PPAC.Migration.ForcingExistentialTransfer
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxLogicalSyntax (binaryCode singleCode)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

structure OpenedBody {m : Nat} (Γ : Context m) (universal : Bool)
    (w z f alpha b A B t x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) : Prop where
  tailNatural : Derives Γ (.mem (v 8) w)
  prefixed : Derives Γ (StructuralListSyntax.consCode w t (v 8) (u 7))
  query : Derives Γ (substituted w (u 7) (v 9) alpha f z B x (u 8))
  binderCode : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w (u 4) Parent)
  instanceCode : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z B A t (u 5) (u 8))
  abstracted : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B (u 8) (u 4))

theorem read_opened {m : Nat} {Γ : Context m} (universal : Bool) (w z a f alpha b A B t T S n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (h : Derives Γ (ForcingFreshParentOpening.quantifiedData universal w z a f alpha b A B t T S n x Parent v u)) :
    OpenedBody Γ universal w z f alpha b A B t x Parent v u := by
  have lifted := Derives.conjR (.conjR (.conjR (.conjR h)))
  have target := Derives.conjR (.conjR lifted)
  have raised := Derives.conjL target
  have afterRaised := Derives.conjR target
  have afterPrefix := Derives.conjR afterRaised
  have afterQuery := Derives.conjR afterPrefix
  have inverse := Derives.conjL (.conjR afterQuery)
  have legal := Derives.conjL (SyntaxMixedFormulaJudgment.legal w (v 8) (v 9) a f z B n (u 6) raised)
  exact {
    tailNatural := .conjL (.conjL (.conjR (.conjR (.conjL legal))))
    prefixed := .conjL afterRaised
    query := .conjL afterPrefix
    binderCode := .conjL afterQuery
    instanceCode := .conjR (.conjR (.conjR (.conjR (.conjR inverse))))
    abstracted := .conjR (.conjR afterQuery) }

/-- Transfer a proof across two original existential queries already opened
at the same fresh variable. The callback receives the real shared body table
and the checked proof of the opened source body under `G↑ ∧ body`. -/
theorem from_openings {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t T S n q x y P Q G : Fin m)
    (v : Fin 10 → Fin m) (u s : Fin 9 → Fin m)
    (hLeft : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t T S n x P v u))
    (hRight : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t T S q y Q v s))
    (hG : Derives Γ (formulaCode w G z b))
    (hp : Derives Γ (implication test w z b G P))
    (step : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Extra Local : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r G) Extra) →
      Derives Δ (binaryCode 0 (r w) Extra (r (u 8)) Local) →
      Derives Δ (formulaCode (r w) Local (r z) (r B)) →
      Derives Δ (substituted (r w) (r (u 7)) (r (v 9)) (r alpha) (r f) (r z) (r B) (r x) (r (u 8))) →
      Derives Δ (substituted (r w) (r (u 7)) (r (v 9)) (r alpha) (r f) (r z) (r B) (r y) (r (s 8))) →
      Derives Δ (implication test (r w) (r z) (r B) Local (r (u 8))) →
      Derives Δ (implication test (r w) (r z) (r B) Local (r (s 8)))) :
    Derives Γ (implication test w z b G Q) := by
  let out := implication test w z b G Q
  have base := Derives.conjL hLeft
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have one := Derives.conjL (.conjR (.conjR (.conjR base)))
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR base))))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have left := read_opened false w z a f alpha b A B t T S n x P v u hLeft
  have right := read_opened false w z a f alpha b A B t T S q y Q v s hRight
  have same := StructuralConsUnique.unique hZ w t (v 8) (s 7) (u 7) hw
    (SyntaxTerms.range hZ w z B t hw term) left.tailNatural right.prefixed left.prefixed
  have atRight := SyntaxMixedFormulaJudgmentSubst.subst_r w (s 7) (v 9) alpha f z B y (s 8)
    (u 7) same right.query
  have raised := ForcingFreshParentOpening.weakened_quantified hZ false w z a f alpha b A B t T S q y Q v s hRight
  have weakenResult := Derives.conjL raised
  have resultOpen := ForcingFreshBackground.derive hZ w z b A B Q (s 6)
    (.conjI hw (.conjI hz (.conjI one weakenResult)))
  have rightType := SyntaxWeakenFreeOutput.source_type hZ w z b B Q (s 6) hw weakenResult
  have rightBound := SyntaxTopFormulaTyping.abstract_target_type w z b A B (s 6) Q resultOpen
  have rightRaised := SyntaxWeakenFreeOutput.target_type w z b B Q (s 6) weakenResult
  have leftType := SyntaxMixedFormulaJudgment.target_type w (u 7) (v 9) alpha f z B x (u 8) left.query
  refine eliminate_objects hZ 1 (fun r e => SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r G) (e 0))
    (SyntaxWeakenFreeOutput.exists_output hZ w z b B G hw (.conjI hG big)) out ?_
  intro l Δ r e hZ₁ carry weak
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hExtra := SyntaxWeakenFreeOutput.target_type (r w) (r z) (r b) (r B) (r G) (e 0) weak
  have hBody := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (carry leftType)
  refine eliminate_objects hZ₁ 1 (fun t' k => (Formula.mem (k 0) (t' (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (t' (r w)) (SyntaxAtomSyntax.two (t' (e 0)) (t' (r (u 8))))
      (k 0) (t' (r z)) (t' (r B)))) ?_ (out.rename r) ?_
  · exact of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingProofContext.and_exists hZ₁ (r w) (r z) (r B) (e 0) (r (u 8)) hw₁ hExtra hBody)
  intro l₁ Γ₁ t' k hZ₂ move hK
  let ρ := t' ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r t') (move (carry p))
  have law := Derives.conjL (.conjR hK)
  have localType := Derives.conjR (.conjR hK)
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have weakened := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ t') (move weak)
  have project := ForcingRelationGuardProof.project hZ₂ test true (ρ w) (ρ z) (ρ B)
    (t' (e 0)) (ρ (u 8)) (k 0) hw₂ hz₂
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ t') (move hExtra))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass leftType)) localType law
  have pBody := step ρ (t' (e 0)) (k 0) hZ₂ pass weakened law localType
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass left.query))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atRight)) project
  have introduced := ForcingDensityGuards.introduce_from_instance hZ₂ (ρ w) (ρ z) (ρ B) (ρ A) (ρ t)
    (k 0) (ρ (s 8)) (ρ (s 5)) (ρ (s 6)) hw₂ hz₂ localType
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ ρ) (pass right.instanceCode))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ ρ) (pass (.conjR raised))) pBody
  have closed := ForcingDensityGuards.witness_discharge hZ₂ (ρ w) (ρ z) (ρ b) (ρ A) (ρ B)
    (ρ G) (t' (e 0)) (ρ (u 8)) (ρ (u 4)) (ρ P) (k 0) (ρ Q) (ρ (s 6)) hw₂ hz₂
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass hG)) weakened
    (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ ρ) (pass left.abstracted))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ ρ) (pass left.binderCode)) law
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass rightType))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass rightBound))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass rightRaised))
    (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ ρ) (pass resultOpen))
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass hp)) introduced
  exact of_eq (rename_comp out r t').symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm closed)

/-- The child comparison is evaluated at the actual weakened outer guard,
extended by the opened source body, and the common fresh witness table. -/
def BodyTransfer {m : Nat} (Γ : Context m) (w z a f b G x y : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (B T S Extra Local X Y : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (successor B (r b)) →
    Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) Extra) →
    Derives Δ (binaryCode 0 (r w) Extra X Local) →
    Derives Δ (formulaCode (r w) Local (r z) B) →
    Derives Δ (substituted (r w) T S (r a) (r f) (r z) B (r x) X) →
    Derives Δ (substituted (r w) T S (r a) (r f) (r z) B (r y) Y) →
    Derives Δ (implication test (r w) (r z) B Local X) →
    Derives Δ (implication test (r w) (r z) B Local Y)

open ForcingFreshParentOpening (quantifiedInput quantifiedInput_rename quantifiedData quantifiedData_rename)

/-- Use one generated weakened table and the same fresh variable for
both actual universal or existential queries. -/
theorem with_paired_openings {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w z a f alpha b A B t T S n q x y P Q : Fin m)
    (hLeft : Derives Γ (quantifiedInput universal w z a f alpha b A B t T S n x P))
    (hRight : Derives Γ (quantifiedInput universal w z a f alpha b A B t T S q y Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 10 → Fin l) (u p : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (quantifiedData universal (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B)
        (r t) (r T) (r S) (r n) (r x) (r P) v u) →
      Derives Δ (quantifiedData universal (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B)
        (r t) (r T) (r S) (r q) (r y) (r Q) v p) → Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL hLeft
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR hLeft))))
  have outer := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hLeft)))))))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal w T S a f z b n P outer)
  refine eliminate_objects hZ 10 (fun r v => ForcingWeakenedImages.data
    (r w) (r a) (r f) (r z) (r b) (r B) (r T) (r S) v)
    (ForcingWeakenedImages.produce hZ w a f z b B T S (.conjI hw (.conjI big tables))) out ?_
  intro l Δ r v hZ₁ carry images
  have inLeft := of_eq (quantifiedInput_rename universal _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry hLeft)
  have inRight := of_eq (quantifiedInput_rename universal _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry hRight)
  have left := ForcingFreshParentOpening.produce_quantified_at_images hZ₁ universal
    (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B) (r t) (r T) (r S) (r n) (r x) (r P)
    v inLeft images
  have right := ForcingFreshParentOpening.produce_quantified_at_images hZ₁ universal
    (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B) (r t) (r T) (r S) (r q) (r y) (r Q)
    v inRight images
  refine eliminate_objects hZ₁ 9 (fun s u => quantifiedData universal
    (s (r w)) (s (r z)) (s (r a)) (s (r f)) (s (r alpha)) (s (r b)) (s (r A)) (s (r B))
    (s (r t)) (s (r T)) (s (r S)) (s (r n)) (s (r x)) (s (r P)) (s ∘ v) u)
    left (out.rename r) ?_
  intro l₁ Δ₁ s u hZ₂ move openedLeft
  have raisedRight := of_eq (ForcingFreshParentOpening.quantifiedAtImages_rename universal
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move right)
  refine of_eq (rename_comp out r s).symm ?_
  let e := s ∘ r
  refine eliminate_objects hZ₂ 9 (fun t' p => quantifiedData universal
    (t' (e w)) (t' (e z)) (t' (e a)) (t' (e f)) (t' (e alpha)) (t' (e b)) (t' (e A)) (t' (e B))
    (t' (e t)) (t' (e T)) (t' (e S)) (t' (e q)) (t' (e y)) (t' (e Q)) (t' ∘ s ∘ v) p)
    raisedRight (out.rename e) ?_
  intro l₂ Δ₂ t' p hZ₃ next openedRight
  let ρ := t' ∘ e
  have pass {F : Formula m} (pr : Derives Γ F) : Derives Δ₂ (F.rename ρ) :=
    of_eq (rename_comp F e t') (next (of_eq (rename_comp F r s) (move (carry pr))))
  have openedLeft' := of_eq (quantifiedData_rename universal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t')
    (next openedLeft)
  exact of_eq (rename_comp out e t').symm
    (use ρ (t' ∘ s ∘ v) (t' ∘ u) p hZ₃ pass openedLeft' openedRight)

theorem from_queries_at_fresh_term {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t T S n q x y P Q G : Fin m)
    (hLeft : Derives Γ (quantifiedInput false w z a f alpha b A B t T S n x P))
    (hRight : Derives Γ (quantifiedInput false w z a f alpha b A B t T S q y Q))
    (hG : Derives Γ (formulaCode w G z b))
    (hp : Derives Γ (implication test w z b G P))
    (step : BodyTransfer Γ w z alpha f b G x y) :
    Derives Γ (implication test w z b G Q) := by
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR hLeft))))
  refine with_paired_openings hZ false w z a f alpha b A B t T S n q x y P Q hLeft hRight
    (implication test w z b G Q) ?_
  intro l₂ Δ₂ ρ v u p hZ₃ pass openedLeft' openedRight
  refine of_eq (implication_rename _ _ _ _ _ _ ρ).symm ?_
  refine from_openings hZ₃ (ρ w) (ρ z) (ρ a) (ρ f) (ρ alpha) (ρ b) (ρ A) (ρ B) (ρ t)
    (ρ T) (ρ S) (ρ n) (ρ q) (ρ x) (ρ y) (ρ P) (ρ Q) (ρ G) v u p
    openedLeft' openedRight (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (pass hG))
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass hp)) ?_
  intro l₃ Δ₃ j Extra Local hZ₄ last weak localCtor localType atX atY pX
  let k := j ∘ ρ
  have done {F : Formula m} (pr : Derives Γ F) : Derives Δ₃ (F.rename k) :=
    of_eq (rename_comp F ρ j) (last (pass pr))
  exact step k (k B) (j (u 7)) (j (v 9)) Extra Local (j (u 8)) (j (p 8)) hZ₄ done
    (of_eq (successor_rename _ _ k) (done big)) weak localCtor localType atX atY pX

theorem with_fresh_term {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (wb : Derives Γ (.mem b w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A B t : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor A (r z)) → Derives Δ (successor B (r b)) →
      Derives Δ (SyntaxVariableSyntax.code false (r w) (r z) t) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) B t) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have w0 := SyntaxNumerals.range hZ 0 w z hw hz
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (successor (v 0) (r b)))
    (.impE (OmegaSyntax.step_at w b (.conjL hw)) wb) out ?_
  intro l Δ r scopes hZ₁ carry sizes
  let B := scopes 0
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have wb₁ := carry wb
  have bNext : Derives Δ (successor B (r b)) := .conjR sizes
  have hZero := SyntaxIndexLiftOrder.zero_member hZ₁ (r w) (r b) B (r z) hw₁ wb₁ bNext hz₁
  have fresh := SyntaxTerms.exists_at hZ₁ false (r w) (r z) B (r z) hw₁
    (.conjI (.conjI (carry w0) (.conjL sizes)) hZero)
  refine eliminate_objects hZ₁ 1 (fun s tv => (Formula.mem (tv 0) (s (r w))).conj
    ((SyntaxVariableSyntax.code false (s (r w)) (s (r z)) (tv 0)).conj
      (SyntaxTermSyntax.term (s (r w)) (s (r z)) (s B) (tv 0)))) fresh (out.rename r) ?_
  intro l₁ Δ₁ s ts hZ₂ move term
  let ρ := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry pr))
  refine of_eq (rename_comp out r s).symm ?_
  refine InternalProofTemplates.eliminate_successor hZ₂ (ρ w) (ρ z)
    (of_eq (omega_rename _ ρ) (pass hw)) (pass w0) (out.rename ρ) ?_
  intro l₂ Ξ e A hZ₃ move₁ one
  let σ := e ∘ ρ
  refine of_eq (rename_comp out ρ e).symm (use σ A (e (s B)) (e (ts 0)) hZ₃
    (fun p => of_eq (rename_comp _ ρ e) (move₁ (pass p))) one ?_ ?_ ?_)
  · exact of_eq (successor_rename _ _ (e ∘ s))
      (of_eq (rename_comp _ s e) (move₁ (move bNext)))
  · exact of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (move₁ (.conjL (.conjR term)))
  · exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (move₁ (.conjR (.conjR term)))

/-- Open two literal quantified queries at a generated fresh free-0 term.
Their new scope, witness term and both openings are produced in the same omega. -/
theorem with_paired_query_openings {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w z a f alpha b T S n q x y P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hAlpha : Derives Γ (successor alpha a))
    (leftExists : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n)) (rightExists : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w y q))
    (atLeft : Derives Γ (substituted w T S a f z b n P)) (atRight : Derives Γ (substituted w T S a f z b q Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (one d t : Fin l) (v : Fin 10 → Fin l) (u s : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (quantifiedData universal (r w) (r z) (r a) (r f) (r alpha) (r b) one d t (r T) (r S) (r n) (r x) (r P) v u) →
      Derives Δ (quantifiedData universal (r w) (r z) (r a) (r f) (r alpha) (r b) one d t (r T) (r S) (r q) (r y) (r Q) v s) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have pt := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atLeft
  have wb := Derives.conjR (.conjR (FormulaCodeProperties.guards w P z b pt))
  refine with_fresh_term hZ w z b hw hz wb out ?_
  intro l Δ r A B t hZ₁ carry hOne bNext var term
  have input (body whole query : Fin m)
      (ctor : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body whole))
      (actual : Derives Γ (substituted w T S a f z b whole query)) :
      Derives Δ (quantifiedInput universal (r w) (r z) (r a) (r f) (r alpha) (r b)
        A B t (r T) (r S) (r whole) (r body) (r query)) :=
    .conjI (of_eq (omega_rename _ r) (carry hw)) (.conjI (of_eq (empty_rename _ r) (carry hz))
      (.conjI (of_eq (successor_rename _ _ r) (carry hAlpha)) (.conjI hOne (.conjI bNext
        (.conjI var (.conjI term (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (carry ctor))
          (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry actual)))))))))
  refine with_paired_openings hZ₁ universal (r w) (r z) (r a) (r f) (r alpha) (r b) A B t (r T) (r S)
    (r n) (r q) (r x) (r y) (r P) (r Q) (input x n P leftExists atLeft) (input y q Q rightExists atRight) (out.rename r) ?_
  intro k Ξ s v u v' zf move left right
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s A) (s B) (s t) v u v' zf
    (fun h => of_eq (rename_comp _ r s) (move (carry h))) left right)

/-- Retain the weakened assignment and its fresh head from the very query
being opened. A guard on earlier name parameters can then be weakened
along this assignment and projected inside the local conjunction. -/
def AtOpening {m : Nat} (Γ : Context m) (w z a f alpha b T S n x y P G : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A B t Extra Local Y : Fin l)
    (v : Fin 10 → Fin l) (u : Fin 9 → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (quantifiedData false (r w) (r z) (r a) (r f) (r alpha) (r b) A B t (r T) (r S)
      (r n) (r x) (r P) v u) →
    Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) Extra) →
    Derives Δ (binaryCode 0 (r w) Extra (u 8) Local) →
    Derives Δ (formulaCode (r w) Local (r z) B) →
    Derives Δ (substituted (r w) (u 7) (v 9) (r alpha) (r f) (r z) B (r x) (u 8)) →
    Derives Δ (substituted (r w) (u 7) (v 9) (r alpha) (r f) (r z) B (r y) Y) →
    Derives Δ (implication test (r w) (r z) B Local (u 8)) →
    Derives Δ (implication test (r w) (r z) B Local Y)

theorem from_queries_at_opening {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b T S n q x y P Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hAlpha : Derives Γ (successor alpha a))
    (leftExists : Derives Γ (singleCode 10 w x n)) (rightExists : Derives Γ (singleCode 10 w y q))
    (atLeft : Derives Γ (substituted w T S a f z b n P)) (atRight : Derives Γ (substituted w T S a f z b q Q))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (step : AtOpening Γ w z a f alpha b T S n x y P G) :
    Derives Γ (implication test w z b G Q) := by
  refine with_paired_query_openings hZ false w z a f alpha b T S n q x y P Q hw hz hAlpha leftExists rightExists
    atLeft atRight (implication test w z b G Q) ?_
  intro l Δ r A B t v u v' zf carry left right
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm (from_openings zf (r w) (r z) (r a) (r f) (r alpha)
    (r b) A B t (r T) (r S) (r n) (r q) (r x) (r y) (r P) (r Q) (r G) v u v' left right
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (carry hG))
    (of_eq (implication_rename _ _ _ _ _ _ r) (carry hp)) ?_)
  intro l₁ Δ₁ s Extra Local hZ₂ move weak ctor typed atX atY pX
  exact step (s ∘ r) (s A) (s B) (s t) Extra Local (s (v' 8)) (s ∘ v) (s ∘ u) hZ₂
    (fun pr => of_eq (rename_comp _ r s) (move (carry pr)))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move left))
    weak ctor typed atX atY pX

theorem from_queries {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b T S n q x y P Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hAlpha : Derives Γ (successor alpha a))
    (leftExists : Derives Γ (singleCode 10 w x n)) (rightExists : Derives Γ (singleCode 10 w y q))
    (atLeft : Derives Γ (substituted w T S a f z b n P)) (atRight : Derives Γ (substituted w T S a f z b q Q))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (step : BodyTransfer Γ w z alpha f b G x y) :
    Derives Γ (implication test w z b G Q) := by
  refine from_queries_at_opening hZ w z a f alpha b T S n q x y P Q G hw hz hAlpha leftExists rightExists
    atLeft atRight hG hp ?_
  intro l Δ r A B t Extra Local Y v u zf move opened weak ctor typed atX atY pX
  exact step r B (u 7) (v 9) Extra Local (u 8) Y zf move (.conjL (.conjR (.conjR (.conjR (.conjR (.conjL opened))))))
    weak ctor typed atX atY pX

theorem witness_proof_output {m} {Γ : Context m}
    (w z b G A B : Fin m) (e : Derives Γ (.equal A B))
    (h : Derives Γ (implication test w z b G A)) :
    Derives Γ (implication test w z b G B) := by
  let P := implication test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  exact of_eq (by simp only [P, Formula.instantiate, implication_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P e (of_eq (by simp only [P, Formula.instantiate, implication_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h))

/-- Introduce the actual existential query on a supplied cons table using its concrete term. -/
theorem introduce_existential_at_actual_term {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z a A f b R S n body Parent term names Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a))
    (hTerm : Derives Γ (SyntaxTermSyntax.term w z b term))
    (hG : Derives Γ (formulaCode w G z b))
    (hCtor : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body n))
    (hParent : Derives Γ (substituted w R S a f z b n Parent))
    (hCons : Derives Γ (StructuralListSyntax.consCode w term R names))
    (hBody : Derives Γ (substituted w names S A f z b body Q))
    (pBody : Derives Γ (implication test w z b G Q)) :
    Derives Γ (implication test w z b G Parent) := by
  let out := implication test w z b G Parent
  have hTables := Derives.conjR
    (SyntaxMixedFormulaOutput.input_of_substituted hZ w R S a f z b n Parent hw hParent)
  refine eliminate_objects hZ 5 (fun r v =>
    ForcingExistTailOpening.quantifiedData false (r w) (r R) (r S) (r a) (r f) (r z) (r b)
      (r body) (r Parent) v)
    (ForcingExistTailOpening.quantified_output hZ false w R S a f z b n body Parent hw hCtor hParent) out ?_
  intro l Δ r v hZ1 lift hOpen
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hLift := Derives.conjL (.conjR hOpen)
  have hBound := Derives.conjR (.conjR hOpen)
  have hInput := SyntaxCodedMixedBinderTyping.input_of_lifted (r w) (r R) (r S) (r a) (r f)
    (r z) (r b) (v 1) (v 2) (v 3) (v 4) hLift
  have hEq := OmegaUniversal.successor_unique (r A) (v 1) (r a)
    (ZFContext.arithmetic hZ1).base.extensionality
    (of_eq (successor_rename _ _ r) (lift hA)) (.conjL (.conjR hInput))
  have hDirect := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ hEq
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hBody))
  have hT := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hTerm)
  have hBoundT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hBound
  refine eliminate_objects hZ1 1 (fun s x =>
    SyntaxTopFormulaSyntax.instantiated (s (r w)) (s (r z)) (s (r b)) (s (v 2)) (s (r term)) (s (v 0)) (x 0))
    (SyntaxTopFormulaExistence.instantiate_exists hZ1 (r w) (r z) (r b) (v 2) (r term) (v 0) hw1
      (.conjI (.conjI hT (.conjR (.conjR hInput))) hBoundT)) (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hInst
  let e := s ∘ r
  have carry {P : Formula m} (hp : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift hp))
  have hw2 := of_eq (omega_rename _ s) (move hw1)
  have hAgree := ForcingBinderFormula.native hZ2 (e w) (e z) (e a) (e f) (e b) (s (v 1)) (s (v 2))
    (e R) (e S) (s (v 3)) (s (v 4)) (e term) (e names) (e body) (s (v 0)) (x 0) (e Q)
    hw2 (of_eq (empty_rename _ s) (move hz1))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (carry hTables))
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ s) (move hLift))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hCons))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hBound))
    hInst (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hDirect))
  have pInstance := witness_proof_output (e w) (e z) (e b) (e G) (e Q) (x 0) (eq_symm hAgree)
    (of_eq (implication_rename _ _ _ _ _ _ e) (carry pBody))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (ForcingDensityGuards.introduce_from_instance hZ2 (e w) (e z) (e b) (s (v 2)) (e term)
        (e G) (x 0) (s (v 0)) (e Parent) hw2 (of_eq (empty_rename _ s) (move hz1))
        (of_eq (formulaCode_rename _ _ _ _ e) (carry hG)) hInst
        (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move (.conjL hOpen))) pInstance))

theorem with_actual_existential_body_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b R S n body Parent term : Fin m)
    (hw : Derives Γ (omega w)) (hA : Derives Γ (successor A a))
    (hTerm : Derives Γ (SyntaxTermSyntax.term w z b term))
    (hCtor : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body n))
    (hParent : Derives Γ (substituted w R S a f z b n Parent))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (names Q : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r term) (r R) names) →
      Derives Δ (substituted (r w) names (r S) (r A) (r f) (r z) (r b) (r body) Q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hi := SyntaxMixedFormulaOutput.input_of_substituted hZ w R S a f z b n Parent hw hParent
  have hBody := Derives.conjR (.impE (.conjL
    (FormulaCodeKnownLogical.quantified_iff hZ false w a f body n A hw hCtor hA)) (.conjL hi))
  have hR := Derives.conjL (.conjR hi)
  have hS := Derives.conjR (.conjR hi)
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListSyntax.consCode (r w) (r term) (r R) (v 0)))
    (StructuralConsCore.exists_cons hZ w term R hw (SyntaxTerms.range hZ w z b term hw hTerm)
      (.conjL (.conjL (.conjR (.conjR hR))))) out ?_
  intro l Δ r v hZ1 lift hCons
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have names := TypedArgumentListConstruction.cons_list hZ1 (r w) (r a) (r A) (r z) (r b) (r term) (r R)
    (v 0) hw1 (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hTerm))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hR))
    (.conjR hCons) (of_eq (successor_rename _ _ r) (lift hA))
  refine eliminate_objects hZ1 1 (fun s u => substituted (s (r w)) (s (v 0)) (s (r S)) (s (r A))
    (s (r f)) (s (r z)) (s (r b)) (s (r body)) (u 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists hZ1 (r w) (v 0) (r S) (r A) (r f) (r z) (r b) (r body)
      hw1 (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (lift hBody))
        (.conjI names (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hS)))))
    (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hQ
  let e := s ∘ r
  have carry {P : Formula m} (hp : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift hp))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use e (s (v 0)) (u 0) hZ2 carry (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s)
      (move (.conjR hCons))) hQ)

theorem with_placed_quantifier_child {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (universal : Bool) (w R S a b c d source body placed : Fin m)
    (hw : Derives Γ (omega w))
    (binder : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body source))
    (placement : Derives Γ (substituted w R S a b c d source placed)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (lifted : Fin 4 → Fin l) (atBody : Fin l),
      ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) atBody (r placed)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (r R) (r S) (r a) (r b) (r c) (r d)
        (lifted 0) (lifted 1) (lifted 2) (lifted 3)) →
      Derives Δ (substituted (r w) (lifted 2) (lifted 3) (lifted 0) (r b) (lifted 1) (r d) (r body) atBody) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let tag := SyntaxLogicalSyntax.quantifierTag universal
  have actual := ForcingMixedUnary.single_output hZ tag true
    (by cases universal <;> decide)
    w R S a b c d source body placed hw binder placement
  refine eliminate_objects hZ 1 (fun r v => (singleCode tag (r w) (v 0) (r placed)).conj
    (SyntaxMixedFormulaRecursiveSyntax.advanced (r w) (r body) (r R) (r S) (r a) (r b) (r c) (r d) (v 0)))
    actual out ?_
  intro l Δ r v zf₁ move opened
  refine eliminate_objects zf₁ 4 (fun s k =>
    (SyntaxCodedMixedBinderSyntax.lifted (s (r w)) (s (r R)) (s (r S)) (s (r a)) (s (r b)) (s (r c)) (s (r d))
      (k 0) (k 1) (k 2) (k 3)).conj
    (substituted (s (r w)) (k 2) (k 3) (k 0) (s (r b)) (k 1) (s (r d)) (s (r body)) (s (v 0))))
    (.conjR opened) (out.rename r) ?_
  intro n Θ s k zf₂ up placedChild
  let e := s ∘ r
  have carry {P : Formula m} (pr : Derives Γ P) : Derives Θ (P.rename e) :=
    of_eq (rename_comp P r s) (up (move pr))
  have atBinder := of_eq (SyntaxLogicalSyntax.singleCode_rename tag (r w) (v 0) (r placed) s)
    (up (.conjL opened))
  exact of_eq (rename_comp out r s).symm
    (use e k (s (v 0)) zf₂ carry atBinder (.conjL placedChild) (.conjR placedChild))

/-- Follow the actual substitution through the original name binder and
open the two outputs of its guard-and-matrix conjunction. -/
theorem with_placed_existential_guard {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w R S a b c d source body guard matrix placed : Fin m)
    (hw : Derives Γ (omega w)) (binder : Derives Γ (singleCode 10 w body source))
    (pair : Derives Γ (binaryCode 0 w guard matrix body))
    (placement : Derives Γ (substituted w R S a b c d source placed)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (lifted : Fin 4 → Fin l)
      (atBody atGuard atMatrix : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (singleCode 10 (r w) atBody (r placed)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (r R) (r S) (r a) (r b) (r c) (r d)
        (lifted 0) (lifted 1) (lifted 2) (lifted 3)) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (lifted 2) (lifted 3)
        (lifted 0) (r b) (lifted 1) (r d) (r guard) (r matrix) atBody atGuard atMatrix) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_placed_quantifier_child hZ false w R S a b c d source body placed hw binder placement out ?_
  intro n Θ e k atBody zf₂ carry atBinder lift child
  have children := ForcingFormulaDiagram.binary_output zf₂ 0 (e w) (k 2) (k 3)
    (k 0) (e b) (k 1) (e d) (e body) (e guard) (e matrix) atBody
    (of_eq (omega_rename w e) (carry hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w guard matrix body e) (carry pair)) child
  refine eliminate_objects zf₂ 2 (fun t u => ForcingFormulaDiagram.binaryData 0
    (t (e w)) (t (k 2)) (t (k 3)) (t (k 0)) (t (e b)) (t (k 1)) (t (e d))
    (t (e guard)) (t (e matrix)) (t atBody) (u 0) (u 1)) children (out.rename e) ?_
  intro p Ξ t u zf₃ step actualPair
  let f := t ∘ e
  have pass {P : Formula m} (pr : Derives Γ P) : Derives Ξ (P.rename f) :=
    of_eq (rename_comp P e t) (step (carry pr))
  exact of_eq (rename_comp out e t).symm (use f (t ∘ k) (t atBody) (u 0) (u 1) zf₃ pass
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 (e w) atBody (e placed) t) (step atBinder))
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ t) (step lift))
    actualPair)

private theorem with_placed_right_chain {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (w R S a b c d source near left₁ left₂ far placed : Fin m)
    (hw : Derives Γ (omega w)) (first : Derives Γ (binaryCode kind w left₁ near source))
    (second : Derives Γ (binaryCode kind w left₂ far near))
    (placement : Derives Γ (substituted w R S a b c d source placed)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (actual nearActual firstLeft secondLeft : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (binaryCode kind (r w) firstLeft nearActual (r placed)) →
      Derives Δ (binaryCode kind (r w) secondLeft actual nearActual) →
      Derives Δ (substituted (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r far) actual) →
      Derives Δ (substituted (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r left₁) firstLeft) →
      Derives Δ (substituted (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r left₂) secondLeft) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let data := fun {l} (r : Fin m → Fin l) (L M Q X Y : Fin l) =>
    ForcingFormulaDiagram.binaryData kind (r w) (r R) (r S) (r a) (r b) (r c) (r d) L M Q X Y
  refine eliminate_objects hZ 2 (fun r v => data r (r left₁) (r near) (r placed) (v 0) (v 1))
    (ForcingFormulaDiagram.binary_output hZ kind w R S a b c d source left₁ near placed hw first placement)
    out ?_
  intro l Δ r v zf move actualNear
  have inner := ForcingFormulaDiagram.binary_output zf kind (r w) (r R) (r S) (r a) (r b) (r c) (r d)
    (r near) (r left₂) (r far) (v 1) (of_eq (omega_rename w r) (move hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename kind w left₂ far near r) (move second))
    (.conjR (.conjR actualNear))
  refine eliminate_objects zf 2 (fun s u => data (s ∘ r) (s (r left₂)) (s (r far)) (s (v 1)) (u 0) (u 1))
    inner (out.rename r) ?_
  intro p Θ s u zf₁ step actualFar
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) (u 1) (s (v 1)) (s (v 0)) (u 0) zf₁
      (fun {P} pr => of_eq (rename_comp P r s) (step (move pr)))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (step (.conjL actualNear)))
      (.conjL actualFar) (.conjR (.conjR actualFar))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step (.conjL (.conjR actualNear))))
      (.conjL (.conjR actualFar)))

/-- Constructor proofs on the right branches of the placed forcing shell. -/
structure PlacedExistentialSpine {m : Nat} (Γ : Context m) (w root name : Fin m) where
  qBody : Fin m
  qMember : Fin m
  qRest : Fin m
  qOrder : Fin m
  rExists : Fin m
  rBody : Fin m
  rMember : Fin m
  rRest : Fin m
  rOrder : Fin m
  qHead : Derives Γ (singleCode 9 w qBody root)
  qMemberHead : Derives Γ (binaryCode 2 w qMember qRest qBody)
  qOrderHead : Derives Γ (binaryCode 2 w qOrder rExists qRest)
  rHead : Derives Γ (singleCode 10 w rBody rExists)
  rMemberHead : Derives Γ (binaryCode 0 w rMember rRest rBody)
  rOrderHead : Derives Γ (binaryCode 0 w rOrder name rRest)

def PlacedExistentialSpine.map {m l : Nat} {Γ : Context m} {Δ : Context l} {w root name : Fin m}
    (shell : PlacedExistentialSpine Γ w root name) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    PlacedExistentialSpine Δ (r w) (r root) (r name) where
  qBody := r shell.qBody
  qMember := r shell.qMember
  qRest := r shell.qRest
  qOrder := r shell.qOrder
  rExists := r shell.rExists
  rBody := r shell.rBody
  rMember := r shell.rMember
  rRest := r shell.rRest
  rOrder := r shell.rOrder
  qHead := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move shell.qHead)
  qMemberHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move shell.qMemberHead)
  qOrderHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move shell.qOrderHead)
  rHead := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move shell.rHead)
  rMemberHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move shell.rMemberHead)
  rOrderHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move shell.rOrderHead)

/-- Read the original `∀q∃r∃x` forcing shell down to its name guard
after the actual placement, retaining the three lifted environments. -/
theorem with_placed_forcing_exist_guard_members {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w R S a A B C f c d qM qO rM rO guard matrix source placed : Fin m) (shell : Fin 7 → Fin m)
    (hw : Derives Γ (omega w))
    (shape : Derives Γ (ForcingExistCode.shellData w a A B C f qM qO rM rO guard matrix source shell))
    (placement : Derives Γ (substituted w R S a f c d source placed)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (atQ atR atX : Fin 4 → Fin l)
      (exName atBody atGuard atMatrix : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      (spine : PlacedExistentialSpine Δ (r w) (r placed) exName) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (r R) (r S) (r a) (r f) (r c) (r d)
        (atQ 0) (atQ 1) (atQ 2) (atQ 3)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
        (atR 0) (atR 1) (atR 2) (atR 3)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (atR 2) (atR 3) (atR 0) (r f) (atR 1) (r d)
        (atX 0) (atX 1) (atX 2) (atX 3)) →
      Derives Δ (singleCode 10 (r w) atBody exName) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (atX 2) (atX 3)
        (atX 0) (r f) (atX 1) (r d) (r guard) (r matrix) atBody atGuard atMatrix) →
      Derives Δ (substituted (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
        (r qM) spine.qMember) →
      Derives Δ (substituted (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
        (r (shell 4)) spine.rExists) →
      Derives Δ (substituted (r w) (atR 2) (atR 3) (atR 0) (r f) (atR 1) (r d)
        (r rM) spine.rMember) →
      Derives Δ (substituted (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
        (r qO) spine.qOrder) →
      Derives Δ (substituted (r w) (atR 2) (atR 3) (atR 0) (r f) (atR 1) (r d)
        (r rO) spine.rOrder) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have fromName := Derives.conjR shape
  have fromROrder := Derives.conjR fromName
  have fromRMember := Derives.conjR fromROrder
  have fromR := Derives.conjR fromRMember
  have fromQOrder := Derives.conjR fromR
  have fromQMember := Derives.conjR fromQOrder
  have namePair : Derives Γ (binaryCode 0 w guard matrix (shell 0)) := .conjL (.conjL shape)
  have nameHead : Derives Γ (singleCode 10 w (shell 0) (shell 1)) := .conjL (.conjL fromName)
  have rOrder : Derives Γ (binaryCode 0 w rO (shell 1) (shell 2)) := .conjL (.conjL fromROrder)
  have rMember : Derives Γ (binaryCode 0 w rM (shell 2) (shell 3)) := .conjL (.conjL fromRMember)
  have rHead : Derives Γ (singleCode 10 w (shell 3) (shell 4)) := .conjL (.conjL fromR)
  have qOrder : Derives Γ (binaryCode 2 w qO (shell 4) (shell 5)) := .conjL (.conjL fromQOrder)
  have qMember : Derives Γ (binaryCode 2 w qM (shell 5) (shell 6)) := .conjL (.conjL fromQMember)
  have qHead : Derives Γ (singleCode 9 w (shell 6) source) := .conjL (.conjR fromQMember)
  refine with_placed_quantifier_child hZ true w R S a f c d source (shell 6) placed hw qHead placement out ?_
  intro l Δ r atQ qBody zf move qHeadAt qLift qPlaced
  refine with_placed_right_chain zf 2 (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
    (r (shell 6)) (r (shell 5)) (r qM) (r qO) (r (shell 4)) qBody
    (of_eq (omega_rename w r) (move hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 2 w qM (shell 5) (shell 6) r) (move qMember))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 2 w qO (shell 4) (shell 5) r) (move qOrder))
    qPlaced (out.rename r) ?_
  intro k Θ s exR qRest qMemberAt qOrderAt zf₁ step qMemberHead qOrderHead rPlaced qMemberPlaced qOrderPlaced
  let e := s ∘ r
  have pass {P : Formula m} (pr : Derives Γ P) : Derives Θ (P.rename e) :=
    of_eq (rename_comp P r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine with_placed_quantifier_child zf₁ false (e w) (s (atQ 2)) (s (atQ 3)) (s (atQ 0)) (e f) (s (atQ 1)) (e d)
    (e (shell 4)) (e (shell 3)) exR (of_eq (omega_rename w e) (pass hw))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 w (shell 3) (shell 4) e) (pass rHead)) rPlaced (out.rename e) ?_
  intro p Ξ t atR rBody zf₂ extend rHeadAt rLift rChild
  let g := t ∘ e
  have carry {P : Formula m} (pr : Derives Γ P) : Derives Ξ (P.rename g) :=
    of_eq (rename_comp P e t) (extend (pass pr))
  apply of_eq (rename_comp out e t).symm
  refine with_placed_right_chain zf₂ 0 (g w) (atR 2) (atR 3) (atR 0) (g f) (atR 1) (g d)
    (g (shell 3)) (g (shell 2)) (g rM) (g rO) (g (shell 1)) rBody
    (of_eq (omega_rename w g) (carry hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w rM (shell 2) (shell 3) g) (carry rMember))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w rO (shell 1) (shell 2) g) (carry rOrder))
    rChild (out.rename g) ?_
  intro n Ω u exName rRest rMemberAt rOrderAt zf₃ lift rMemberHead rOrderHead namePlaced rMemberPlaced rOrderPlaced
  let h := u ∘ g
  have renameToName {P : Formula m} (pr : Derives Γ P) : Derives Ω (P.rename h) :=
    of_eq (rename_comp P g u) (lift (carry pr))
  apply of_eq (rename_comp out g u).symm
  refine with_placed_existential_guard zf₃ (h w) (u (atR 2)) (u (atR 3)) (u (atR 0)) (h f) (u (atR 1)) (h d)
    (h (shell 1)) (h (shell 0)) (h guard) (h matrix) exName (of_eq (omega_rename w h) (renameToName hw))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 w (shell 0) (shell 1) h) (renameToName nameHead))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w guard matrix (shell 0) h) (renameToName namePair))
    namePlaced (out.rename h) ?_
  intro n₁ Λ v atX atBody actualGuard actualMatrix zf₄ finish nameBinder xLift atPair
  let eFinal := v ∘ h
  let qMap := v ∘ u ∘ t ∘ s
  let qTailMap := v ∘ u ∘ t
  let rMap := v ∘ u
  have final {P : Formula m} (pr : Derives Γ P) : Derives Λ (P.rename eFinal) :=
    of_eq (rename_comp P h v) (finish (renameToName pr))
  have fromQ {P : Formula l} (pr : Derives Δ P) : Derives Λ (P.rename qMap) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (lift (extend (step pr))))
  have fromQTail {P : Formula k} (pr : Derives Θ P) : Derives Λ (P.rename qTailMap) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (lift (extend pr)))
  have fromR {P : Formula p} (pr : Derives Ξ P) : Derives Λ (P.rename rMap) :=
    of_eq (rename_comp P u v) (finish (lift pr))
  let spine : PlacedExistentialSpine Λ (eFinal w) (eFinal placed) (v exName) := {
    qBody := qMap qBody
    qMember := qTailMap qMemberAt
    qRest := qTailMap qRest
    qOrder := qTailMap qOrderAt
    rExists := qTailMap exR
    rBody := rMap rBody
    rMember := v rMemberAt
    rRest := v rRest
    rOrder := v rOrderAt
    qHead := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ qMap) (fromQ qHeadAt)
    qMemberHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ qTailMap) (fromQTail qMemberHead)
    qOrderHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ qTailMap) (fromQTail qOrderHead)
    rHead := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ rMap) (fromR rHeadAt)
    rMemberHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ v) (finish rMemberHead)
    rOrderHead := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ v) (finish rOrderHead)
  }
  exact of_eq (rename_comp out h v).symm
    (use eFinal (qMap ∘ atQ) (rMap ∘ atR) atX (v exName) atBody actualGuard actualMatrix zf₄ final spine
      (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ qMap) (fromQ qLift))
      (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ rMap) (fromR rLift))
      xLift nameBinder atPair
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ qTailMap) (fromQTail qMemberPlaced))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ qTailMap) (fromQTail rPlaced))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ v) (finish rMemberPlaced))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ qTailMap) (fromQTail qOrderPlaced))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ v) (finish rOrderPlaced)))

/-- Open the same shell for callers that only need the original name guard. -/
theorem with_placed_forcing_exist_guard {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w R S a A B C f c d qM qO rM rO guard matrix source placed : Fin m) (shell : Fin 7 → Fin m)
    (hw : Derives Γ (omega w))
    (shape : Derives Γ (ForcingExistCode.shellData w a A B C f qM qO rM rO guard matrix source shell))
    (placement : Derives Γ (substituted w R S a f c d source placed)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (atQ atR atX : Fin 4 → Fin l)
      (exName atBody atGuard atMatrix : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      PlacedExistentialSpine Δ (r w) (r placed) exName →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (r R) (r S) (r a) (r f) (r c) (r d)
        (atQ 0) (atQ 1) (atQ 2) (atQ 3)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (atQ 2) (atQ 3) (atQ 0) (r f) (atQ 1) (r d)
        (atR 0) (atR 1) (atR 2) (atR 3)) →
      Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (r w) (atR 2) (atR 3) (atR 0) (r f) (atR 1) (r d)
        (atX 0) (atX 1) (atX 2) (atX 3)) →
      Derives Δ (singleCode 10 (r w) atBody exName) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (atX 2) (atX 3)
        (atX 0) (r f) (atX 1) (r d) (r guard) (r matrix) atBody atGuard atMatrix) →
      Derives Δ (out.rename r)) : Derives Γ out  := by
  refine with_placed_forcing_exist_guard_members hZ w R S a A B C f c d qM qO rM rO guard matrix source placed shell
    hw shape placement out ?_
  intro l Δ r atQ atR atX exName atBody atGuard atMatrix zf move spine qLift rLift xLift binder pair _ _ _ _ _
  exact use r atQ atR atX exName atBody atGuard atMatrix zf move spine qLift rLift xLift binder pair

/-- Evaluate the existential at the named term. The body proof is requested on the
actual extended table, and its output is used to introduce the original query. -/
theorem prove_at_witness {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a A f b T S ex body Q term G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hA : Derives Γ (successor A a))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b term)) (hG : Derives Γ (formulaCode w G z b))
    (ctor : Derives Γ (singleCode 10 w body ex)) (atEx : Derives Γ (substituted w T S a f z b ex Q))
    (prove : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D U : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r term) (r T) D) →
      Derives Δ (substituted (r w) D (r S) (r A) (r f) (r z) (r b) (r body) U) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) U)) :
    Derives Γ (implication test w z b G Q) := by
  refine with_actual_existential_body_query zf w z a A f b T S ex body Q term hw hA ht ctor atEx
    (implication test w z b G Q) ?_
  intro l Δ r D U zf₁ move cell bodyAt
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  exact introduce_existential_at_actual_term zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) (of_eq (successor_rename _ _ r) (move hA))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move ht)) (of_eq (formulaCode_rename _ _ _ _ r) (move hG))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move ctor)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atEx))
    cell bodyAt (prove r D U zf₁ move cell bodyAt)

end PPAC.Migration.ForcingExistentialTransfer
