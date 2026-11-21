import PPAC.Migration.ForcingExistentialTransfer
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingConjunctionMono
import PPAC.Migration.ForcingOldParentInstance
import PPAC.Migration.ForcingRawModalBody

/- The universal shell of the fixed source's negative compiler. Compare
the actual mixed queries at one fresh condition and close the same binder. -/
namespace PPAC.Migration.ForcingUniversalTransfer
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename singleCode singleCode_rename)
open SyntaxAtomSyntax (two two_map)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open InternalProofConjunction (proved)
open ForcingFreshParentOpening (quantifiedInput quantifiedData quantifiedData_rename)
open ForcingExistentialTransfer (read_opened with_paired_openings)
open NativeProofQuotation (eliminate_objects)
open HornBinderSyntax (assign lift)
open ForcingConjunctionMono (guardedComparison guardedComparison_at guardedComparison_rename apply_transfer_between)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

theorem close_at_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B G W Y J Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (abG : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G))
    (abY : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B Y J))
    (atQ : Derives Γ (singleCode 9 w J Q)) (pY : Derives Γ (implication test w z B W Y)) :
    Derives Γ (implication test w z b G Q) := by
  let out := implication test w z b G Q
  refine eliminate_objects hZ 1 (fun r v => (binaryCode 2 (r w) (r W) (r Y) (v 0)).conj
    (proved test (r w) (r z) (r B) (v 0))) pY out ?_
  intro l Δ r v hZ₁ carry proof
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have general := InternalProofUniversal.guarded_generalize hZ₁ test (r w) (r z) (r b) (r A) (r B)
    (r G) (r W) (r Y) (r J) (v 0)
    (.conjI hw₁ (.conjI (of_eq (empty_rename _ r) (carry hz))
      (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (carry hG))
        (.conjI (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ r) (carry abG))
          (.conjI (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ r) (carry abY)) proof)))))
  refine eliminate_objects hZ₁ 1 (fun s a => (singleCode 9 (s (r w)) (s (r J)) (a 0)).conj
    (implication test (s (r w)) (s (r z)) (s (r b)) (s (r G)) (a 0))) general (out.rename r) ?_
  intro l₁ Δ₁ s a hZ₂ move rendered
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have same := SyntaxLogicalFields.single_unique hZ₂ 9 (ρ w) (ρ J) (a 0) (ρ Q)
    (of_eq (omega_rename _ ρ) (pass hw)) (.conjL rendered)
    (of_eq (singleCode_rename _ _ _ _ ρ) (pass atQ))
  let part := implication test (ρ w).castSucc (ρ z).castSucc (ρ b).castSucc (ρ G).castSucc (Fin.last l₁)
  have instanceAt (q : Fin l₁) : part.instantiate q = implication test (ρ w) (ρ z) (ρ b) (ρ G) q := by
    simp only [part, Formula.instantiate, implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have result := of_eq (instanceAt (ρ Q))
    (Derives.eqSubst part same (of_eq (instanceAt (a 0)).symm (.conjR rendered)))
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm result)

/-- The body is already queried at the actual fresh term. The comparison
may use a different compiled child code on that same term table. -/
def BodyTransfer {m : Nat} (Γ : Context m) (w z alpha f b G x y : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (B T S W X Y : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (successor B (r b)) →
    Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) W) →
    Derives Δ (substituted (r w) T S (r alpha) (r f) (r z) B (r x) X) →
    Derives Δ (substituted (r w) T S (r alpha) (r f) (r z) B (r y) Y) →
    Derives Δ (implication test (r w) (r z) B W X) →
    Derives Δ (implication test (r w) (r z) B W Y)

theorem from_openings_using {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t T S n q x y P Q G : Fin m)
    (v : Fin 10 → Fin m) (u s : Fin 9 → Fin m)
    (hLeft : Derives Γ (quantifiedData true w z a f alpha b A B t T S n x P v u))
    (hRight : Derives Γ (quantifiedData true w z a f alpha b A B t T S q y Q v s))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (step : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (W : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r G) W) →
      Derives Δ (implication test (r w) (r z) (r B) W (r (u 8))) →
      Derives Δ (implication test (r w) (r z) (r B) W (r (s 8)))) : Derives Γ (implication test w z b G Q) := by
  let out := implication test w z b G Q
  have base := Derives.conjL hLeft
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have one := Derives.conjL (.conjR (.conjR (.conjR base)))
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR base))))
  have right := read_opened true w z a f alpha b A B t T S q y Q v s hRight
  refine eliminate_objects hZ 1 (fun r c => SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r G) (c 0))
    (SyntaxWeakenFreeOutput.exists_output hZ w z b B G hw (.conjI hG big)) out ?_
  intro l Δ r c hZ₁ carry weak
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have hG₁ := of_eq (formulaCode_rename _ _ _ _ r) (carry hG)
  have openP := of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry hLeft)
  have pX := ForcingOldParentInstance.from_opened hZ₁ test (r w) (r z) (r a) (r f) (r alpha) (r b)
    (r A) (r B) (r t) (r T) (r S) (r n) (r x) (r P) (r G) (c 0) (r ∘ v) (r ∘ u)
    openP weak (of_eq (implication_rename _ _ _ _ _ _ r) (carry hp))
  have pY := step r (c 0) hZ₁ carry weak pX
  have abG := ForcingFreshBackground.derive hZ₁ (r w) (r z) (r b) (r A) (r B) (r G) (c 0)
    (.conjI hw₁ (.conjI hz₁ (.conjI (of_eq (successor_rename _ _ r) (carry one)) weak)))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (close_at_query hZ₁ (r w) (r z) (r b) (r A) (r B) (r G) (c 0) (r (s 8)) (r (s 4)) (r Q)
      hw₁ hz₁ hG₁ abG (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ r) (carry right.abstracted))
      (of_eq (singleCode_rename _ _ _ _ r) (carry right.binderCode)) pY)

theorem from_openings {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t T S n q x y P Q G : Fin m)
    (v : Fin 10 → Fin m) (u s : Fin 9 → Fin m)
    (hLeft : Derives Γ (quantifiedData true w z a f alpha b A B t T S n x P v u))
    (hRight : Derives Γ (quantifiedData true w z a f alpha b A B t T S q y Q v s))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (step : BodyTransfer Γ w z alpha f b G x y) : Derives Γ (implication test w z b G Q) := by
  have base := Derives.conjL hLeft
  have hw := Derives.conjL base
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR base))))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have left := read_opened true w z a f alpha b A B t T S n x P v u hLeft
  have right := read_opened true w z a f alpha b A B t T S q y Q v s hRight
  have same := StructuralConsUnique.unique hZ w t (v 8) (s 7) (u 7) hw
    (SyntaxTerms.range hZ w z B t hw term) left.tailNatural right.prefixed left.prefixed
  have atY := SyntaxMixedFormulaJudgmentSubst.subst_r w (s 7) (v 9) alpha f z B y (s 8)
    (u 7) same right.query
  refine from_openings_using hZ w z a f alpha b A B t T S n q x y P Q G v u s hLeft hRight hG hp ?_
  intro l Δ r W zf carry weak pX
  exact step r (r B) (r (u 7)) (r (v 9)) W (r (u 8)) (r (s 8)) zf carry
    (of_eq (successor_rename _ _ r) (carry big)) weak
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry left.query))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atY)) pX

/-- Use the original fixed-fresh opening at the actual universal queries,
then instantiate, transfer the body, and generalize the result. -/
theorem from_queries_at_fresh_term {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t T S n q x y P Q G : Fin m)
    (hLeft : Derives Γ (quantifiedInput true w z a f alpha b A B t T S n x P))
    (hRight : Derives Γ (quantifiedInput true w z a f alpha b A B t T S q y Q))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (step : BodyTransfer Γ w z alpha f b G x y) : Derives Γ (implication test w z b G Q) := by
  refine with_paired_openings hZ true w z a f alpha b A B t T S n q x y P Q hLeft hRight
    (implication test w z b G Q) ?_
  intro l Δ r v u p hZ₁ carry openedLeft openedRight
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm ?_
  refine from_openings hZ₁ (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B) (r t) (r T) (r S)
    (r n) (r q) (r x) (r y) (r P) (r Q) (r G) v u p openedLeft openedRight
    (of_eq (formulaCode_rename _ _ _ _ r) (carry hG))
    (of_eq (implication_rename _ _ _ _ _ _ r) (carry hp)) ?_
  intro l₁ Δ₁ s B' T' S' W X Y hZ₂ move bNext weak atX atY pX
  exact step (s ∘ r) B' T' S' W X Y hZ₂
    (fun proof => of_eq (rename_comp _ r s) (move (carry proof))) bNext weak atX atY pX

theorem implication_at_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G X Y U V I J : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hX : Derives Γ (formulaCode w X z b))
    (hY : Derives Γ (formulaCode w Y z b))
    (hU : Derives Γ (formulaCode w U z b)) (hV : Derives Γ (formulaCode w V z b))
    (hI : Derives Γ (formulaCode w I z b))
    (left : Derives Γ (binaryCode 2 w X U I)) (right : Derives Γ (binaryCode 2 w Y V J))
    (hyp : Derives Γ (implication test w z b G I))
    (step : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 0 (r w) (r G) (r Y) H) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r Y)) →
      (Derives Δ (implication test (r w) (r z) (r b) H (r X)) →
        Derives Δ (implication test (r w) (r z) (r b) H (r U))) →
      Derives Δ (implication test (r w) (r z) (r b) H (r V))) :
    Derives Γ (implication test w z b G J) := by
  let out := implication test w z b G J
  have conjunction := ForcingProofContext.and_exists hZ w z b G Y hw hG hY
  refine eliminate_objects hZ 1 (fun r k => (Formula.mem (k 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (two (r G) (r Y)) (k 0) (r z) (r b)))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, two_map]; rfl) conjunction) out ?_
  intro l Δ r k hZ₁ carry typed
  let H := k 0
  have typeH := Derives.conjR (.conjR typed)
  have atH := Derives.conjL (.conjR typed)
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have liftType {K : Fin m} (h : Derives Γ (formulaCode w K z b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (carry h)
  have pG := ForcingRelationGuardProof.project hZ₁ test false (r w) (r z) (r b) (r G) (r Y) H
    hw₁ hz₁ (liftType hG) (liftType hY) typeH atH
  have pY := ForcingRelationGuardProof.project hZ₁ test true (r w) (r z) (r b) (r G) (r Y) H
    hw₁ hz₁ (liftType hG) (liftType hY) typeH atH
  have pI := ForcingRelationGuardProof.chain hZ₁ test (r w) (r z) (r b) H (r G) (r I) hw₁ hz₁
    typeH (liftType hG) (liftType hI) pG (of_eq (implication_rename _ _ _ _ _ _ r) (carry hyp))
  have pV := step r H hZ₁ carry atH typeH pY fun pX =>
    ForcingDensityGuards.apply_under_background hZ₁ (r w) (r z) (r b) H (r X) (r U) (r I)
      hw₁ hz₁ typeH (liftType hX) (liftType hU) (of_eq (binaryCode_rename _ _ _ _ _ r) (carry left)) pX pI
  have curried := InternalProofCurry.from_implication hZ₁ test (r w) (r z) (r b) (r G) (r Y) H (r V)
    hw₁ hz₁ (liftType hG) (liftType hY) (liftType hV) atH pV
  refine eliminate_objects hZ₁ 1 (fun s v => (binaryCode 2 (s (r w)) (s (r Y)) (s (r V)) (v 0)).conj
    (implication test (s (r w)) (s (r z)) (s (r b)) (s (r G)) (v 0))) curried (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move check
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have same := SyntaxLogicalFields.binary_unique hZ₂ 2 (ρ w) (ρ Y) (ρ V) (v 0) (ρ J)
    (of_eq (omega_rename _ ρ) (pass hw)) (.conjL check) (of_eq (binaryCode_rename _ _ _ _ _ ρ) (pass right))
  let part := implication test (ρ w).castSucc (ρ z).castSucc (ρ b).castSucc (ρ G).castSucc (Fin.last l₁)
  have instanceAt (q : Fin l₁) : part.instantiate q = implication test (ρ w) (ρ z) (ρ b) (ρ G) q := by
    simp only [part, Formula.instantiate, implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have result := of_eq (instanceAt (ρ J)) (Derives.eqSubst part same (of_eq (instanceAt (v 0)).symm (.conjR check)))
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm result)

/-- Apply the left refutation to the reverse transfer of the actual right
child, then discharge that child in the exact right implication. -/
theorem refutation_at_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G X Y Bot I J : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hX : Derives Γ (formulaCode w X z b))
    (hY : Derives Γ (formulaCode w Y z b)) (hBot : Derives Γ (formulaCode w Bot z b))
    (hI : Derives Γ (formulaCode w I z b))
    (left : Derives Γ (binaryCode 2 w X Bot I)) (right : Derives Γ (binaryCode 2 w Y Bot J))
    (hyp : Derives Γ (implication test w z b G I))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 0 (r w) (r G) (r Y) H) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r Y)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r X))) :
    Derives Γ (implication test w z b G J) :=
  implication_at_query hZ w z b G X Y Bot Bot I J hw hz hG hX hY hBot hBot hI left right hyp
    (fun r H zf carry atH typeH pY applyLeft => applyLeft (child r H zf carry atH typeH pY))

private theorem implication_fields {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b X Y Q : Fin m) (hw : Derives Γ (omega w))
    (code : Derives Γ (binaryCode 2 w X Y Q)) (type : Derives Γ (formulaCode w Q z b)) :
    Derives Γ ((formulaCode w X z b).conj (formulaCode w Y z b)) :=
  .conjR (.impE (.conjL (FormulaCodeKnownLogical.binary2_iff hZ w z b X Y Q hw code)) type)

/-- Discharge both shared guard implications after transporting the consequent under their joint assumptions. -/
theorem guarded_consequent_at_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G M O I J L R P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (hP : Derives Γ (formulaCode w P z b)) (hQ : Derives Γ (formulaCode w Q z b))
    (memberLeft : Derives Γ (binaryCode 2 w M L P)) (memberRight : Derives Γ (binaryCode 2 w M R Q))
    (orderLeft : Derives Γ (binaryCode 2 w O I L)) (orderRight : Derives Γ (binaryCode 2 w O J R))
    (pP : Derives Γ (implication test w z b G P))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r G)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r M)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r O)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r I)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r J))) :
    Derives Γ (implication test w z b G Q) := by
  have leftOuter := implication_fields hZ w z b M L P hw memberLeft hP
  have hM := Derives.conjL leftOuter
  have hL := Derives.conjR leftOuter
  have hR := Derives.conjR (implication_fields hZ w z b M R Q hw memberRight hQ)
  have leftInner := implication_fields hZ w z b O I L hw orderLeft hL
  have hO := Derives.conjL leftInner
  have hI := Derives.conjR leftInner
  have hJ := Derives.conjR (implication_fields hZ w z b O J R hw orderRight hR)
  refine implication_at_query hZ w z b G M M L R P Q hw hz hG hM hM hL hR hP
    memberLeft memberRight pP ?_
  intro l Δ r A zf move cA hA pM mpM
  have type₁ {K : Fin m} (h : Derives Γ (formulaCode w K z b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (move h)
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hz₁ := of_eq (empty_rename _ r) (move hz)
  have pG := ForcingRelationGuardProof.project zf test false (r w) (r z) (r b) (r G) (r M) A
    hw₁ hz₁ (type₁ hG) (type₁ hM) hA cA
  refine implication_at_query zf (r w) (r z) (r b) A (r O) (r O) (r I) (r J) (r L) (r R)
    hw₁ hz₁ hA (type₁ hO) (type₁ hO) (type₁ hI) (type₁ hJ) (type₁ hL)
    (of_eq (binaryCode_rename _ _ _ _ _ r) (move orderLeft))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (move orderRight)) (mpM pM) ?_
  intro l₁ Ξ s D zf₁ raise cD hD pO mpO
  let ρ := s ∘ r
  have carry {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (raise (move p))
  have type₂ {K : Fin m} (h : Derives Γ (formulaCode w K z b)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have hw₂ := of_eq (omega_rename _ ρ) (carry hw)
  have hz₂ := of_eq (empty_rename _ ρ) (carry hz)
  have aType := of_eq (formulaCode_rename _ _ _ _ s) (raise hA)
  have pA := ForcingRelationGuardProof.project zf₁ test false (ρ w) (ρ z) (ρ b) (s A) (ρ O) D
    hw₂ hz₂ aType (type₂ hO) hD cD
  have underA {K : Fin m} (h : Derives Γ (formulaCode w K z b))
      (p : Derives Δ (implication test (r w) (r z) (r b) A (r K))) :=
    ForcingRelationGuardProof.chain zf₁ test (ρ w) (ρ z) (ρ b) D (s A) (ρ K)
      hw₂ hz₂ hD aType (type₂ h) pA (of_eq (implication_rename _ _ _ _ _ _ s) (raise p))
  exact child ρ D zf₁ carry hD (underA hG pG) (underA hM pM) pO (mpO pO)

/-- Transfer behind the same two opened guards, keeping their proof context
available to the reverse child comparison. -/
theorem guarded_refutation_at_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G M O X Y Bot I J L R P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (hP : Derives Γ (formulaCode w P z b)) (hQ : Derives Γ (formulaCode w Q z b))
    (memberLeft : Derives Γ (binaryCode 2 w M L P)) (memberRight : Derives Γ (binaryCode 2 w M R Q))
    (orderLeft : Derives Γ (binaryCode 2 w O I L)) (orderRight : Derives Γ (binaryCode 2 w O J R))
    (tailLeft : Derives Γ (binaryCode 2 w X Bot I)) (tailRight : Derives Γ (binaryCode 2 w Y Bot J))
    (pP : Derives Γ (implication test w z b G P))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r G)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r M)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r O)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r Y)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r X))) :
    Derives Γ (implication test w z b G Q) := by
  have leftOuter := implication_fields hZ w z b M L P hw memberLeft hP
  have hM := Derives.conjL leftOuter
  have hL := Derives.conjR leftOuter
  have hR := Derives.conjR (implication_fields hZ w z b M R Q hw memberRight hQ)
  have leftInner := implication_fields hZ w z b O I L hw orderLeft hL
  have hO := Derives.conjL leftInner
  have hI := Derives.conjR leftInner
  have hJ := Derives.conjR (implication_fields hZ w z b O J R hw orderRight hR)
  have leftTail := implication_fields hZ w z b X Bot I hw tailLeft hI
  have hX := Derives.conjL leftTail
  have hBot := Derives.conjR leftTail
  have hY := Derives.conjL (implication_fields hZ w z b Y Bot J hw tailRight hJ)
  refine guarded_consequent_at_query hZ w z b G M O I J L R P Q hw hz hG hP hQ memberLeft memberRight
    orderLeft orderRight pP ?_
  intro l₁ Ξ ρ D zf₁ carry hD pG pM pO pI
  have type₂ {K : Fin m} (h : Derives Γ (formulaCode w K z b)) := of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have hw₂ := of_eq (omega_rename _ ρ) (carry hw)
  have hz₂ := of_eq (empty_rename _ ρ) (carry hz)
  refine refutation_at_query zf₁ (ρ w) (ρ z) (ρ b) D (ρ X) (ρ Y) (ρ Bot) (ρ I) (ρ J)
    hw₂ hz₂ hD (type₂ hX) (type₂ hY) (type₂ hBot) (type₂ hI)
    (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry tailLeft))
    (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry tailRight)) pI ?_
  intro l₂ Ω e H zf₂ enter cH hH pY
  let σ := e ∘ ρ
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename σ) :=
    of_eq (rename_comp F ρ e) (enter (carry p))
  have hw₃ := of_eq (omega_rename _ σ) (pass hw)
  have hz₃ := of_eq (empty_rename _ σ) (pass hz)
  have type₃ {K : Fin m} (h : Derives Γ (formulaCode w K z b)) :=
    of_eq (formulaCode_rename _ _ _ _ σ) (pass h)
  have dType := of_eq (formulaCode_rename _ _ _ _ e) (enter hD)
  have pD := ForcingRelationGuardProof.project zf₂ test false (σ w) (σ z) (σ b) (e D) (σ Y) H
    hw₃ hz₃ dType (type₃ hY) hH cH
  have underD {K : Fin m} (h : Derives Γ (formulaCode w K z b))
      (p : Derives Ξ (implication test (ρ w) (ρ z) (ρ b) D (ρ K))) :=
    ForcingRelationGuardProof.chain zf₂ test (σ w) (σ z) (σ b) H (e D) (σ K)
      hw₃ hz₃ hH dType (type₃ h) pD (of_eq (implication_rename _ _ _ _ _ _ e) (enter p))
  exact child σ H zf₂ pass hH (underD hG pG) (underD hM pM) (underD hO pO) pY

private structure NegativeBody {k m : Nat} (Γ : Context m) (R : Formula (k+2))
    (w z a f alpha B t D S j N n Q : Fin m) where
  cv : Fin 5 → Fin m
  sv : Fin 4 → Fin m
  gv : Fin 4 → Fin m
  tv : Fin 2 → Fin m
  compiler : Derives Γ (ForcingNegCode.data R w a alpha f j N n cv)
  shell : Derives Γ (ForcingNegCode.shellData w a alpha f (cv 3) (cv 4) (cv 2) n sv)
  guards : Derives Γ (ForcingRawModalBody.guardData R w D S alpha f z B t
    (cv 1) (cv 3) (cv 4) (sv 1) (sv 2) Q gv)
  tail : Derives Γ (ForcingFormulaDiagram.binaryData 2 w D S alpha f z B
    (cv 2) (sv 0) (gv 3) (tv 0) (tv 1))

private def NegativeBody.map {k m l : Nat} {Γ : Context m} {Δ : Context l} {R : Formula (k+2)}
    {w z a f alpha B t D S j N n Q : Fin m}
    (h : NegativeBody Γ R w z a f alpha B t D S j N n Q) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    NegativeBody Δ R (r w) (r z) (r a) (r f) (r alpha) (r B) (r t) (r D) (r S) (r j) (r N) (r n) (r Q) :=
  ⟨r ∘ h.cv, r ∘ h.sv, r ∘ h.gv, r ∘ h.tv,
    of_eq (ForcingNegCode.data_rename _ _ _ _ _ _ _ _ _ r) (carry h.compiler),
    of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ _ r) (carry h.shell),
    of_eq (ForcingRawModalBody.guardData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry h.guards),
    of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry h.tail)⟩

private theorem with_negative_body {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z a f alpha b A B t T S j N n x P : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (openN : Derives Γ (quantifiedData true w z a f alpha b A B t T S n x P v u))
    (compiler : Derives Γ (ForcingNegCode.compiled R w a alpha f j N n))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      NegativeBody Δ R (r w) (r z) (r a) (r f) (r alpha) (r B) (r t) (r (u 7)) (r (v 9))
        (r j) (r N) (r n) (r (u 8)) → Derives Δ (out.rename r)) : Derives Γ out := by
  let hw := Derives.conjL (.conjL openN)
  have decoded := ForcingRawModalBody.from_negative hZ R w z a f alpha b A B t T S j N n x P v u openN compiler
  refine eliminate_objects hZ 5 (fun r cv => ForcingRawModalBody.negativeAt R
    (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B) (r t) (r T) (r S) (r j) (r N)
    (r n) (r x) (r P) (r ∘ v) (r ∘ u) cv) decoded out ?_
  intro l Δ r cv zf move atShell
  refine eliminate_objects zf 4 (fun s sv => ForcingRawModalBody.negativeRecord R
    (s (r w)) (s (r z)) (s (r a)) (s (r f)) (s (r alpha)) (s (r b)) (s (r A)) (s (r B))
    (s (r t)) (s (r T)) (s (r S)) (s (r j)) (s (r N)) (s (r n)) (s (r x)) (s (r P))
    (s ∘ r ∘ v) (s ∘ r ∘ u) (s ∘ cv) sv) atShell (out.rename r) ?_
  intro l₁ Ξ s sv zf₁ raise shell
  let ρ := s ∘ r
  let c := s ∘ cv
  have atCompiler := Derives.conjL (.conjR shell)
  have literal := Derives.conjL (.conjR (.conjR shell))
  have toGuard := Derives.conjR (.conjR (.conjR shell))
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (raise (move p))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 4 (fun e gv => ForcingRawModalBody.guardData R (e (ρ w))
    (e (ρ (u 7))) (e (ρ (v 9))) (e (ρ alpha)) (e (ρ f)) (e (ρ z)) (e (ρ B)) (e (ρ t))
    (e (c 1)) (e (c 3)) (e (c 4)) (e (sv 1)) (e (sv 2)) (e (ρ (u 8))) gv) toGuard (out.rename ρ) ?_
  intro l₂ Ω e gv zf₂ enter guards
  let σ := e ∘ ρ
  have keep {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename σ) :=
    of_eq (rename_comp F ρ e) (enter (pass p))
  have tailCode := of_eq (binaryCode_rename 2 (ρ w) (c 2) (sv 0) (sv 1) e)
    (enter (.conjL (.conjL (.conjR literal))))
  have tailQuery : Derives Ω (substituted (σ w) (σ (u 7)) (σ (v 9)) (σ alpha) (σ f)
      (σ z) (σ B) (e (sv 1)) (gv 3)) :=
    .conjR (.conjR (.conjR (.conjL guards)))
  have tail := ForcingFormulaDiagram.binary_output zf₂ 2 (σ w) (σ (u 7)) (σ (v 9)) (σ alpha)
    (σ f) (σ z) (σ B) (e (sv 1)) (e (c 2)) (e (sv 0)) (gv 3)
    (of_eq (omega_rename _ σ) (keep hw)) tailCode tailQuery
  apply of_eq (rename_comp out ρ e).symm
  refine eliminate_objects zf₂ 2 (fun d tv => ForcingFormulaDiagram.binaryData 2 (d (σ w))
    (d (σ (u 7))) (d (σ (v 9))) (d (σ alpha)) (d (σ f)) (d (σ z)) (d (σ B))
    (d (e (c 2))) (d (e (sv 0))) (d (gv 3)) (tv 0) (tv 1)) tail (out.rename σ) ?_
  intro l₃ Θ d tv zf₃ bind fields
  let τ := d ∘ e
  apply of_eq (rename_comp out σ d).symm
  exact use (d ∘ σ) zf₃ (fun p => of_eq (rename_comp _ σ d) (bind (keep p)))
    ⟨τ ∘ c, τ ∘ sv, d ∘ gv, tv,
      of_eq (ForcingNegCode.data_rename _ _ _ _ _ _ _ _ _ τ)
        (of_eq (rename_comp _ e d) (bind (enter atCompiler))),
      of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ _ τ)
        (of_eq (rename_comp _ e d) (bind (enter literal))),
      of_eq (ForcingRawModalBody.guardData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d) (bind guards),
      fields⟩

private theorem guard_output_eq {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (side : Bool)
    (w D D' S a f z b h h' N N' Q Q' : Fin m) (hw : Derives Γ (omega w))
    (heads : Derives Γ (.equal h h')) (tables : Derives Γ (.equal D' D))
    (left : Derives Γ (ForcingGuardCode.compiled side R w a f h N))
    (right : Derives Γ (ForcingGuardCode.compiled side R w a f h' N'))
    (atQ : Derives Γ (substituted w D S a f z b N Q))
    (atQ' : Derives Γ (substituted w D' S a f z b N' Q')) : Derives Γ (.equal Q Q') := by
  let slot := ForcingGuardCode.compiled side R w.castSucc a.castSucc f.castSucc (Fin.last m) N.castSucc
  have placed (x : Fin m) : slot.instantiate x = ForcingGuardCode.compiled side R w a f x N := by
    simp only [slot, Formula.instantiate, ForcingGuardCode.compiled_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have shifted := of_eq (placed h') (Derives.eqSubst slot heads (of_eq (placed h).symm left))
  have same := ForcingGuardCode.unique hZ side R w a f h' N N' hw shifted right
  exact SyntaxMixedFormulaOutputInduction.unique hZ w D S a f z b N' Q Q' hw
    (SyntaxMixedFormulaJudgmentSubst.subst_n w D S a f z b N Q N' same atQ)
    (SyntaxMixedFormulaJudgmentSubst.subst_r w D' S a f z b N' Q' D tables atQ')

private theorem transfer_opened_negative_body {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z a f alpha b t D D' S j N N' n n' P Q G : Fin m)
    (left : NegativeBody Γ R w z a f alpha b t D S j N n P)
    (right : NegativeBody Γ R w z a f alpha b t D' S j N' n' Q)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (tables : Derives Γ (.equal D' D))
    (hG : Derives Γ (formulaCode w G z b))
    (hP : Derives Γ (formulaCode w P z b)) (hQ : Derives Γ (formulaCode w Q z b))
    (hp : Derives Γ (implication test w z b G P))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r G)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r (left.gv 1))) →
      Derives Δ (implication test (r w) (r z) (r b) H (r (left.gv 2))) →
      Derives Δ (implication test (r w) (r z) (r b) H (r (right.tv 0))) →
      Derives Δ (implication test (r w) (r z) (r b) H (r (left.tv 0)))) :
    Derives Γ (implication test w z b G Q) := by
  have headEq := Derives.conjR (SyntaxMixedImageBinderAlign.head_unique hZ w alpha f
    (left.cv 0) (left.cv 1) (right.cv 0) (right.cv 1) hw (.conjL left.compiler) (.conjL right.compiler))
  have leftGuards := Derives.conjL left.guards
  have rightGuards := Derives.conjL right.guards
  have memberLeft := Derives.conjL leftGuards
  have memberRight := Derives.conjL rightGuards
  have memberEq := guard_output_eq hZ R false w D D' S alpha f z b (left.cv 1) (right.cv 1)
    (left.cv 3) (right.cv 3) (left.gv 1) (right.gv 1) hw headEq tables
    (.conjL (.conjR (.conjR left.compiler))) (.conjL (.conjR (.conjR right.compiler)))
    (.conjL (.conjR memberLeft)) (.conjL (.conjR memberRight))
  have orderLeft := Derives.conjR leftGuards
  have orderRight := Derives.conjR rightGuards
  have orderEq := guard_output_eq hZ R true w D D' S alpha f z b (left.cv 1) (right.cv 1)
    (left.cv 4) (right.cv 4) (left.gv 2) (right.gv 2) hw headEq tables
    (.conjL (.conjR (.conjR (.conjR left.compiler)))) (.conjL (.conjR (.conjR (.conjR right.compiler))))
    (.conjL (.conjR orderLeft)) (.conjL (.conjR orderRight))
  have sameRawBot := SyntaxConstructors.unique hZ 0 0 w Fin.elim0 (left.sv 0) (right.sv 0) hw
    (.conjL (.conjL left.shell)) (.conjL (.conjL right.shell))
  have botEq := SyntaxMixedFormulaOutputInduction.unique hZ w D S alpha f z b
    (right.sv 0) (left.tv 1) (right.tv 1) hw
    (SyntaxMixedFormulaJudgmentSubst.subst_n w D S alpha f z b
      (left.sv 0) (left.tv 1) (right.sv 0) sameRawBot (.conjR (.conjR left.tail)))
    (SyntaxMixedFormulaJudgmentSubst.subst_r w D' S alpha f z b
      (right.sv 0) (right.tv 1) D tables (.conjR (.conjR right.tail)))
  exact guarded_refutation_at_query hZ w z b G (left.gv 1) (left.gv 2)
    (left.tv 0) (right.tv 0) (left.tv 1) (left.gv 3) (right.gv 3) (left.gv 0) (right.gv 0) P Q
    hw hz hG hP hQ (.conjL memberLeft)
    (ProjectCompilerUniqueTransport.binary_left 2 w (right.gv 1) (right.gv 0) Q (left.gv 1)
      (eq_symm memberEq) (.conjL memberRight))
    (.conjL orderLeft)
    (ProjectCompilerUniqueTransport.binary_left 2 w (right.gv 2) (right.gv 3) (right.gv 0) (left.gv 2)
      (eq_symm orderEq) (.conjL orderRight))
    (.conjL left.tail)
    (ProjectCompilerUniqueTransport.binary_right 2 w (right.tv 0) (right.tv 1) (right.gv 3)
      (left.tv 1) (eq_symm botEq) (.conjL right.tail)) hp child

/-- The reverse induction step receives direct queries of the two original
children on the same table updated at the freshly selected condition. -/
def NegativeChildTransfer {k m : Nat} (Γ : Context m) (R : Formula (k+2))
    (w z a alpha f b G t j T S N N' : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 10 → Fin l)
    (B E W M O X Y H head rawM rawO : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (successor B (r b)) →
    Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) B (r T) (r S) v) →
    Derives Δ ((ForcingGuardOpening.result false R (r w) (r z) (r f) B (r t) (v 9) (r alpha) head rawM M).conj
      (ForcingGuardOpening.result true R (r w) (r z) (r f) B (r t) (v 9) (r alpha) head rawO O)) →
    Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) W) →
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) B (v 9) (r j) (r t) E) →
    Derives Δ (substituted (r w) (v 8) E (r a) (r f) (r z) B (r N) X) →
    Derives Δ (substituted (r w) (v 8) E (r a) (r f) (r z) B (r N') Y) →
    Derives Δ (formulaCode (r w) H (r z) B) →
    Derives Δ (implication test (r w) (r z) B H W) →
    Derives Δ (implication test (r w) (r z) B H M) →
    Derives Δ (implication test (r w) (r z) B H O) →
    Derives Δ (implication test (r w) (r z) B H Y) →
    Derives Δ (implication test (r w) (r z) B H X)

/-- Recover the reverse transfer for the two actual child queries from a
single quantified object proof. Eligibility is needed at the weakened and
updated tables, with the guards proved at the freshly opened background. -/
theorem negative_child_of_guarded_comparison {k m : Nat} {Γ : Context m} (R : Formula (k+2))
    (w z a alpha f b G t j T S N N' : Fin m) (guard : Formula (m+4))
    (compared : Derives Γ (guardedComparison test w z a f N N' guard))
    (eligibility : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 10 → Fin l)
      (B E W M O H head rawM rawO : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor B (r b)) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) B (r T) (r S) v) →
      Derives Δ ((ForcingGuardOpening.result false R (r w) (r z) (r f) B (r t) (v 9) (r alpha) head rawM M).conj
        (ForcingGuardOpening.result true R (r w) (r z) (r f) B (r t) (v 9) (r alpha) head rawO O)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) W) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) B (v 9) (r j) (r t) E) →
      Derives Δ (formulaCode (r w) H (r z) B) →
      Derives Δ (implication test (r w) (r z) B H W) →
      Derives Δ (implication test (r w) (r z) B H M) →
      Derives Δ (implication test (r w) (r z) B H O) →
      Derives Δ ((guard.rename (lift 4 r)).rename (assign 4 (Fin.cases B (Fin.cases (v 8) (two E H)))))) :
    NegativeChildTransfer Γ R w z a alpha f b G t j T S N N' := by
  intro l Δ r v B E W M O X Y H head rawM rawO zf carry next tables guards weak updated atX atY typeH pW pM pO pY
  let env : Fin 4 → Fin l := Fin.cases B (Fin.cases (v 8) (two E H))
  have legal := eligibility r v B E W M O H head rawM rawO zf carry next tables guards weak updated typeH pW pM pO
  have paired := guardedComparison_at test (r w) (r z) (r a) (r f) (r N) (r N')
    (guard.rename (lift 4 r)) env legal typeH
    (of_eq (guardedComparison_rename _ _ _ _ _ _ _ _ r) (carry compared))
  exact apply_transfer_between test (r w) (r z) (r a) (r f) B H (fun _ => v 8) (fun _ => E)
    (two (r N') (r N)) Y X (.conjR paired) atY atX pY

private theorem from_paired_negative_openings {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z a f alpha b A B t T S j N N' n q x y P Q G : Fin m)
    (v : Fin 10 → Fin m) (u s : Fin 9 → Fin m)
    (hLeft : Derives Γ (quantifiedData true w z a f alpha b A B t T S n x P v u))
    (hRight : Derives Γ (quantifiedData true w z a f alpha b A B t T S q y Q v s))
    (left : Derives Γ (ForcingNegCode.compiled R w a alpha f j N n))
    (right : Derives Γ (ForcingNegCode.compiled R w a alpha f j N' q))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G P))
    (child : NegativeChildTransfer Γ R w z a alpha f b G t j T S N N') :
    Derives Γ (implication test w z b G Q) := by
  have base := Derives.conjL hLeft
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR base))))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have images := Derives.conjL (.conjR hLeft)
  have lists := SyntaxMixedImageCodePairs.term_lists w (v 6) (v 7) a f z B (v 8) (v 9)
    (.conjR (.conjR (.conjR (.conjR images))))
  have openedLeft := read_opened true w z a f alpha b A B t T S n x P v u hLeft
  have openedRight := read_opened true w z a f alpha b A B t T S q y Q v s hRight
  have tables := StructuralConsUnique.unique hZ w t (v 8) (s 7) (u 7) hw
    (SyntaxTerms.range hZ w z B t hw term) openedLeft.tailNatural openedRight.prefixed openedLeft.prefixed
  have typeLeft := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ openedLeft.query
  have typeRight := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ openedRight.query
  refine from_openings_using hZ w z a f alpha b A B t T S n q x y P Q G v u s hLeft hRight hG hp ?_
  intro l Δ r W zf carry weak pX
  let out := implication test (r w) (r z) (r B) W (r (s 8))
  refine with_negative_body zf R (r w) (r z) (r a) (r f) (r alpha) (r b) (r A) (r B) (r t) (r T)
    (r S) (r j) (r N) (r n) (r x) (r P) (r ∘ v) (r ∘ u)
    (of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry hLeft))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (carry left)) out ?_
  intro l₁ Ξ e zf₁ move first
  let ρ := e ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r e) (move (carry p))
  refine with_negative_body zf₁ R (ρ w) (ρ z) (ρ a) (ρ f) (ρ alpha) (ρ b) (ρ A) (ρ B) (ρ t) (ρ T)
    (ρ S) (ρ j) (ρ N') (ρ q) (ρ y) (ρ Q) (ρ ∘ v) (ρ ∘ s)
    (of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (pass hRight))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (pass right)) (out.rename e) ?_
  intro l₂ Ω d zf₂ enter second
  let σ := d ∘ ρ
  let K := d (e W)
  have keep {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename σ) :=
    of_eq (rename_comp F ρ d) (enter (pass p))
  have retain {F : Formula l} (p : Derives Δ F) : Derives Ω (F.rename (d ∘ e)) :=
    of_eq (rename_comp F e d) (enter (move p))
  have wk := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ (d ∘ e)) (retain weak)
  have hW := SyntaxWeakenFreeOutput.target_type (σ w) (σ z) (σ b) (σ B) (σ G) K wk
  let first := first.map d enter
  refine of_eq (rename_comp out e d).symm (of_eq (implication_rename _ _ _ _ _ _ (d ∘ e)).symm ?_)
  refine transfer_opened_negative_body zf₂ R (σ w) (σ z) (σ a) (σ f) (σ alpha) (σ B) (σ t)
    (σ (u 7)) (σ (s 7)) (σ (v 9)) (σ j) (σ N) (σ N') (σ n) (σ q) (σ (u 8)) (σ (s 8)) K first second
    (of_eq (omega_rename _ σ) (keep hw)) (of_eq (empty_rename _ σ) (keep hz)) (keep tables) hW
    (of_eq (formulaCode_rename _ _ _ _ σ) (keep typeLeft))
    (of_eq (formulaCode_rename _ _ _ _ σ) (keep typeRight))
    (of_eq (implication_rename _ _ _ _ _ _ (d ∘ e)) (retain pX)) ?_
  intro l₃ Θ i H zf₃ bind hH pW pM pO pY
  let τ := i ∘ σ
  have pass₃ {F : Formula m} (p : Derives Γ F) : Derives Θ (F.rename τ) :=
    of_eq (rename_comp F σ i) (bind (keep p))
  have hw₃ := of_eq (omega_rename _ τ) (pass₃ hw)
  have term₃ := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ τ) (pass₃ term)
  have lists₃ := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (pass₃ lists)
  let answer := implication test (τ w) (τ z) (τ B) H (i (first.tv 0))
  have update := ForcingReflexiveImages.exists_replacement zf₃ (τ w) (τ f) (τ z) (τ B)
    (τ (v 9)) (τ j) (τ t) hw₃ (.conjR lists₃) term₃
  refine eliminate_objects zf₃ 1 (fun e y => ForcingReflexiveImages.replacement
    (e (τ w)) (e (τ f)) (e (τ z)) (e (τ B)) (e (τ (v 9))) (e (τ j)) (e (τ t)) (y 0))
    update answer ?_
  intro l₄ Λ e u' zf₄ weaken updated
  let δ := e ∘ τ
  let E := u' 0
  have pass₄ {F : Formula m} (p : Derives Γ F) : Derives Λ (F.rename δ) :=
    of_eq (rename_comp F τ e) (weaken (pass₃ p))
  have hw₄ := of_eq (omega_rename _ δ) (pass₄ hw)
  have hz₄ := of_eq (empty_rename _ δ) (pass₄ hz)
  have term₄ := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ δ) (pass₄ term)
  have cons := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ δ) (pass₄ openedLeft.prefixed)
  have selectedLists : Derives Λ (SyntaxMixedImageCodeSyntax.termLists
      (δ w) (δ a) (δ f) (δ z) (δ B) (δ (v 8)) E) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ δ) (pass₄ (.conjL lists)))
      (ForcingReflexiveImages.target_type (δ w) (δ f) (δ z) (δ B) (δ (v 9)) (δ j) (δ t) E updated)
  let left := (first.map i bind).map e weaken
  let right := (second.map i bind).map e weaken
  have atX := ForcingRawNegTail.query_after_update zf₄ (δ w) (δ z) (δ a) (δ alpha) (δ f) (δ B)
    (δ (v 8)) (δ (u 7)) (δ (v 9)) (δ j) (δ t) E (δ N) (left.cv 2) (left.tv 0)
    hw₄ hz₄ term₄ cons updated (.conjL (.conjR left.compiler)) (.conjL (.conjR left.tail)) selectedLists
  have rightQuery := SyntaxMixedFormulaJudgmentSubst.subst_r (δ w) (δ (s 7)) (δ (v 9))
    (δ alpha) (δ f) (δ z) (δ B) (right.cv 2) (right.tv 0) (δ (u 7))
    (pass₄ tables) (.conjL (.conjR right.tail))
  have atY := ForcingRawNegTail.query_after_update zf₄ (δ w) (δ z) (δ a) (δ alpha) (δ f) (δ B)
    (δ (v 8)) (δ (u 7)) (δ (v 9)) (δ j) (δ t) E (δ N') (right.cv 2) (right.tv 0)
    hw₄ hz₄ term₄ cons updated (.conjL (.conjR right.compiler)) rightQuery selectedLists
  refine of_eq (implication_rename _ _ _ _ _ _ e).symm ?_
  exact child δ (δ ∘ v) (δ B) E (e (i K)) (e (i (first.gv 1))) (e (i (first.gv 2)))
    (left.tv 0) (right.tv 0) (e H) (left.cv 1) (left.cv 3) (left.cv 4) zf₄ pass₄
    (of_eq (successor_rename _ _ δ) (pass₄ big))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ δ) (pass₄ images))
    (.conjR left.guards)
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ (e ∘ i))
      (of_eq (rename_comp _ i e) (weaken (bind wk))))
    updated atX atY (of_eq (formulaCode_rename _ _ _ _ e) (weaken hH))
    (of_eq (implication_rename _ _ _ _ _ _ e) (weaken pW))
    (of_eq (implication_rename _ _ _ _ _ _ e) (weaken pM))
    (of_eq (implication_rename _ _ _ _ _ _ e) (weaken pO))
    (of_eq (implication_rename _ _ _ _ _ _ e) (weaken pY))

/-- Read both original negative compilers at one fresh term, transfer the
queried guarded body, and close the exact right universal. -/
theorem from_negative_queries_at_fresh_term {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z a f alpha b A B t T S j N N' P P' Q Q' G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (alphaNext : Derives Γ (successor alpha a)) (one : Derives Γ (successor A z))
    (big : Derives Γ (successor B b)) (var : Derives Γ (SyntaxVariableSyntax.code false w z t))
    (term : Derives Γ (SyntaxTermSyntax.term w z B t))
    (left : Derives Γ (ForcingNegCode.compiled R w a alpha f j N P))
    (right : Derives Γ (ForcingNegCode.compiled R w a alpha f j N' P'))
    (atQ : Derives Γ (substituted w T S a f z b P Q)) (atQ' : Derives Γ (substituted w T S a f z b P' Q'))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G Q))
    (child : NegativeChildTransfer Γ R w z a alpha f b G t j T S N N') :
    Derives Γ (implication test w z b G Q') := by
  let out := implication test w z b G Q'
  refine eliminate_objects hZ 1 (fun r v => (singleCode 9 (r w) (v 0) (r P)).conj
    (formulaCode (r w) (v 0) (r alpha) (r f))) (ForcingNegCode.body_output R w a alpha f j N P left) out ?_
  intro l Δ r v hZ₁ carry first
  have sndBody := of_eq (ForcingNegCode.bodyOutput_rename _ _ _ _ r)
    (carry (ForcingNegCode.body_output R w a alpha f j N' P' right))
  refine eliminate_objects hZ₁ 1 (fun s u => (singleCode 9 (s (r w)) (u 0) (s (r P'))).conj
    (formulaCode (s (r w)) (u 0) (s (r alpha)) (s (r f)))) sndBody (out.rename r) ?_
  intro l₁ Δ₁ s u hZ₂ move second
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have x := of_eq (singleCode_rename _ _ _ _ s) (move (.conjL first))
  have y := Derives.conjL second
  have input (U V body : Fin l₁) (ctor : Derives Δ₁ (singleCode 9 (ρ w) body U))
      (query : Derives Δ₁ (substituted (ρ w) (ρ T) (ρ S) (ρ a) (ρ f) (ρ z) (ρ b) U V)) :
      Derives Δ₁ (quantifiedInput true (ρ w) (ρ z) (ρ a) (ρ f) (ρ alpha) (ρ b) (ρ A) (ρ B)
        (ρ t) (ρ T) (ρ S) U body V) :=
    .conjI (of_eq (omega_rename _ ρ) (pass hw)) (.conjI (of_eq (empty_rename _ ρ) (pass hz))
      (.conjI (of_eq (successor_rename _ _ ρ) (pass alphaNext)) (.conjI (of_eq (successor_rename _ _ ρ) (pass one))
        (.conjI (of_eq (successor_rename _ _ ρ) (pass big))
          (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ ρ) (pass var))
            (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass term)) (.conjI ctor query)))))))
  refine of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm ?_)
  refine with_paired_openings hZ₂ true (ρ w) (ρ z) (ρ a) (ρ f) (ρ alpha) (ρ b) (ρ A) (ρ B)
    (ρ t) (ρ T) (ρ S) (ρ P) (ρ P') (s (v 0)) (u 0) (ρ Q) (ρ Q')
    (input _ _ _ x (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atQ)))
    (input _ _ _ y (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atQ')))
    (implication test (ρ w) (ρ z) (ρ b) (ρ G) (ρ Q')) ?_
  intro m₂ Ω d v' u' s' zf₁ enter openedLeft openedRight
  let σ := d ∘ ρ
  have keep {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename σ) :=
    of_eq (rename_comp F ρ d) (enter (pass p))
  refine of_eq (implication_rename _ _ _ _ _ _ d).symm ?_
  refine from_paired_negative_openings zf₁ R (σ w) (σ z) (σ a) (σ f) (σ alpha) (σ b)
    (σ A) (σ B) (σ t) (σ T) (σ S) (σ j) (σ N) (σ N') (σ P) (σ P') (d (s (v 0))) (d (u 0))
    (σ Q) (σ Q') (σ G) v' u' s' openedLeft openedRight
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ σ) (keep left))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ σ) (keep right))
    (of_eq (formulaCode_rename _ _ _ _ σ) (keep hG)) (of_eq (implication_rename _ _ _ _ _ _ σ) (keep hp)) ?_
  intro l₂ Θ e v B₁ E W M O X Y H head rawM rawO zf₂ bind
  exact child (e ∘ σ) v B₁ E W M O X Y H head rawM rawO zf₂
    (fun p => of_eq (rename_comp _ σ e) (bind (keep p)))

/-- Generate the fresh condition variable in the same omega before
opening the two actual compiler queries. -/
theorem from_negative_queries {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z a f alpha b T S j N N' P P' Q Q' G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (alphaNext : Derives Γ (successor alpha a))
    (left : Derives Γ (ForcingNegCode.compiled R w a alpha f j N P))
    (right : Derives Γ (ForcingNegCode.compiled R w a alpha f j N' P'))
    (atQ : Derives Γ (substituted w T S a f z b P Q)) (atQ' : Derives Γ (substituted w T S a f z b P' Q'))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (B t : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor B (r b)) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) B t) →
      NegativeChildTransfer Δ R (r w) (r z) (r a) (r alpha) (r f) (r b) (r G) t (r j) (r T) (r S) (r N) (r N')) :
    Derives Γ (implication test w z b G Q') := by
  have wb := Derives.conjR (.conjR (FormulaCodeProperties.guards w G z b hG))
  refine ForcingExistentialTransfer.with_fresh_term hZ w z b hw hz wb (implication test w z b G Q') ?_
  intro l Δ r A B t zf carry one big var term
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (from_negative_queries_at_fresh_term zf R (r w) (r z) (r a) (r f) (r alpha) (r b)
      A B t (r T) (r S) (r j) (r N) (r N') (r P) (r P') (r Q) (r Q') (r G)
      (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
      (of_eq (successor_rename _ _ r) (carry alphaNext)) one big var term
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (carry left))
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (carry right))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ'))
      (of_eq (formulaCode_rename _ _ _ _ r) (carry hG))
      (of_eq (implication_rename _ _ _ _ _ _ r) (carry hp))
      (child r B t zf carry big term))

/-- The negative compiler case sends both actual child compilations at the
same strict source child to the induction step. -/
theorem from_negative_compilations {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (leftAtoms rightAtoms : ForcingAtomCode.Templates k) (R : Formula (k+2)) (H : Formula (k+1))
    (w z a A B C f j n x P P' b T S Q Q' G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (singleCode 4 w x n))
    (left : Derives Γ (ForcingCodeRecursion.compiledFor leftAtoms R H w z f j a n P))
    (right : Derives Γ (ForcingCodeRecursion.compiledFor rightAtoms R H w z f j a n P'))
    (atQ : Derives Γ (substituted w T S a f z b P Q)) (atQ' : Derives Γ (substituted w T S a f z b P' Q'))
    (hG : Derives Γ (formulaCode w G z b)) (hp : Derives Γ (implication test w z b G Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D t X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem (r x) (r n)) →
      Derives Δ (ForcingCodeRecursion.compiledFor leftAtoms R H (r w) (r z) (r f) (r j) (r a) (r x) X) →
      Derives Δ (ForcingCodeRecursion.compiledFor rightAtoms R H (r w) (r z) (r f) (r j) (r a) (r x) Y) →
      Derives Δ (successor D (r b)) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) D t) →
      NegativeChildTransfer Δ R (r w) (r z) (r a) (r A) (r f) (r b) (r G) t (r j) (r T) (r S) X Y) :
    Derives Γ (implication test w z b G Q') := by
  let out := implication test w z b G Q'
  have hx := SyntaxLogicalFields.single_bound hZ 4 w x n hw head
  refine ForcingCodeUnary.with_compiled_childFor leftAtoms hZ 0 R H w z f j a A B C n P x
    hw hn hA hB hC head left out ?_
  intro l Δ r X hZ₁ carry _ hX negX
  refine ForcingCodeUnary.with_compiled_childFor rightAtoms hZ₁ 0 R H (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) (r n) (r P') (r x) (of_eq (omega_rename _ r) (carry hw))
    (of_eq (OrdinalSyntax.ordinal_rename _ r) (carry hn)) (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (successor_rename _ _ r) (carry hB)) (of_eq (successor_rename _ _ r) (carry hC))
    (of_eq (singleCode_rename _ _ _ _ r) (carry head))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ r) (carry right)) (out.rename r) ?_
  intro l₁ Ξ s Y hZ₂ move _ hY negY
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  refine of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm ?_)
  refine from_negative_queries hZ₂ R (ρ w) (ρ z) (ρ a) (ρ f) (ρ A) (ρ b) (ρ T) (ρ S) (ρ j)
    (s X) Y (ρ P) (ρ P') (ρ Q) (ρ Q') (ρ G)
    (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
    (of_eq (successor_rename _ _ ρ) (pass hA))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ s) (move negX)) negY
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atQ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atQ'))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass hp)) ?_
  intro l₂ Ω u D t hZ₃ lift next term
  let σ := u ∘ ρ
  change NegativeChildTransfer Ω R (σ w) (σ z) (σ a) (σ A) (σ f) (σ b) (σ G) t (σ j) (σ T) (σ S) (u (s X)) (u Y)
  exact child σ D t (u (s X)) (u Y) hZ₃
    (fun p => of_eq (rename_comp _ ρ u) (lift (pass p))) (lift (pass hx))
    (of_eq (by simp only [ForcingCodeRecursion.compiled_renameFor]; rfl) (lift (move hX)))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ u) (lift hY)) next term

end PPAC.Migration.ForcingUniversalTransfer
