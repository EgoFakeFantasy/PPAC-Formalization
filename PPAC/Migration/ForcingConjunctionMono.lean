import PPAC.Migration.ForcingProofContext
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.NativeProofQuotation

/-! The conjunction branch of pinned ForcingQuotient.force_mono.
Both actual mixed parent queries produce their own child outputs internally.
The child induction hypotheses are OBJECT universal formulas, not host
callbacks or assumed proofs of the parent. Original projection, chain and
conditional conjunction generate original Root proofs under the SAME G.
This branch does not assert the full formula induction or final Con. -/
namespace PPAC.Migration.ForcingConjunctionMono
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def point {m} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) (P Q : Fin m) : Formula m :=
  ((substituted w (R 0) (S 0) a f z b (n 0) P).conj
    (substituted w (R 1) (S 1) a f z b (n 1) Q)).imp
      ((implication test w z b G P).imp (implication test w z b G Q))
private theorem point_rename {m l} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) (P Q : Fin m) (ρ : Fin m → Fin l) :
    (point test w z a f b G R S n P Q).rename ρ =
      point test (ρ w) (ρ z) (ρ a) (ρ f) (ρ b) (ρ G)
        (ρ ∘ R) (ρ ∘ S) (ρ ∘ n) (ρ P) (ρ Q) := by
  simp only [point, Formula.rename, substituted_rename, implication_rename, Function.comp_apply]
private def body {m} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) : Formula (m+2) :=
  point test (old 2 w) (old 2 z) (old 2 a) (old 2 f) (old 2 b) (old 2 G)
    (old 2 ∘ R) (old 2 ∘ S) (old 2 ∘ n) (slot 2 0) (slot 2 1)

/-- Conditional Root transport for two independent raw formula codes, at
their actual substitutions and under the same checked guard `G`. -/
def transferBetween {m} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 2 (body test w z a f b G R S n)

theorem transferBetween_rename {m l} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) (ρ : Fin m → Fin l) :
    (transferBetween test w z a f b G R S n).rename ρ =
      transferBetween test (ρ w) (ρ z) (ρ a) (ρ f) (ρ b) (ρ G) (ρ ∘ R) (ρ ∘ S) (ρ ∘ n) := by
  simp only [transferBetween, OriginalUniversalBlock.allMany_rename, body, point_rename,
    Function.comp_def, lift_old, lift_slot]

/-- Conditional Root-proof transport for every two internal query outputs.
The original induction supplies this formula for each child. It retains
arbitrary G so the parent projections can feed those SAME child hypotheses. -/
def transfer {m} (test : Formula 1) (w z a f b G : Fin m)
    (R S : Fin 2 → Fin m) (n : Fin m) : Formula m :=
  transferBetween test w z a f b G R S (fun _ => n)
theorem transfer_rename {m l} (test : Formula 1) (w z a f b G : Fin m)
    (R S : Fin 2 → Fin m) (n : Fin m) (ρ : Fin m → Fin l) :
    (transfer test w z a f b G R S n).rename ρ =
      transfer test (ρ w) (ρ z) (ρ a) (ρ f) (ρ b) (ρ G)
        (fun i => ρ (R i)) (fun i => ρ (S i)) (ρ n) :=
  transferBetween_rename test w z a f b G R S (fun _ => n) ρ

theorem apply_transfer_between {m} {Γ : Context m} (test : Formula 1) (w z a f b G : Fin m)
    (R S n : Fin 2 → Fin m) (P Q : Fin m)
    (hi : Derives Γ (transferBetween test w z a f b G R S n))
    (hP : Derives Γ (substituted w (R 0) (S 0) a f z b (n 0) P))
    (hQ : Derives Γ (substituted w (R 1) (S 1) a f z b (n 1) Q))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) := by
  have h : Derives Γ (point test w z a f b G R S n P Q) := of_eq
    (by simp only [body, point_rename, Function.comp_def, assign_old, assign_slot]; rfl)
    (OriginalUniversalBlock.at_many 2 _ (SyntaxAtomSyntax.two P Q) hi)
  exact .impE (.impE h (.conjI hP hQ)) hp

/-- Close the two query-output binders over a shared pair of term tables. -/
theorem transferBetween_of_queries {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (w z a f b G T S X Y : Fin m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (P Q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r X) P) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r Y) Q) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) P) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) Q)) :
    Derives Γ (transferBetween test w z a f b G (fun _ => T) (fun _ => S) (SyntaxAtomSyntax.two X Y)) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  apply Derives.impI
  let r := old (m := m) 2
  let v := slot (m := m) 2
  let B := (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r X) (v 0)).conj
    (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r Y) (v 1))
  let E := implication test (r w) (r z) (r b) (r G) (v 0)
  let Δ := Context.add E (Context.add B (raisedContext 2 Γ))
  have hB : Derives Δ B := .hyp (Or.inr (Or.inl rfl))
  exact use r (v 0) (v 1) (ZFContext.add (HornBinderRules.zf_body 2 hZ B) E)
    (fun h => .weaken (fun _ p => Or.inr p) (HornBinderRules.under_body 2 h B))
    (.conjL hB) (.conjR hB) (.hyp (Or.inl rfl))

theorem apply_transfer {m} {Γ : Context m} (test : Formula 1) (w z a f b G : Fin m)
    (R S : Fin 2 → Fin m) (n P Q : Fin m)
    (hi : Derives Γ (transfer test w z a f b G R S n))
    (hP : Derives Γ (substituted w (R 0) (S 0) a f z b n P))
    (hQ : Derives Γ (substituted w (R 1) (S 1) a f z b n Q))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) :=
  apply_transfer_between test w z a f b G R S (fun _ => n) P Q hi hP hQ hp

private theorem at_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S x y : Fin 2 → Fin m) (P Q X Y U V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b))
    (htP : Derives Γ (formulaCode w P z b))
    (h0 : Derives Γ (ForcingFormulaDiagram.binaryData 0 w (R 0) (S 0) a f z b (x 0) (y 0) P X Y))
    (h1 : Derives Γ (ForcingFormulaDiagram.binaryData 0 w (R 1) (S 1) a f z b (x 1) (y 1) Q U V))
    (hx : Derives Γ (transferBetween test w z a f b G R S x))
    (hy : Derives Γ (transferBetween test w z a f b G R S y))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) := by
  have htX := SyntaxMixedFormulaJudgment.target_type w (R 0) (S 0) a f z b (x 0) X (.conjL (.conjR h0))
  have htY := SyntaxMixedFormulaJudgment.target_type w (R 0) (S 0) a f z b (y 0) Y (.conjR (.conjR h0))
  have htU := SyntaxMixedFormulaJudgment.target_type w (R 1) (S 1) a f z b (x 1) U (.conjL (.conjR h1))
  have htV := SyntaxMixedFormulaJudgment.target_type w (R 1) (S 1) a f z b (y 1) V (.conjR (.conjR h1))
  have px := ForcingRelationGuardProof.project hZ test false w z b X Y P hw hz htX htY htP (.conjL h0)
  have py := ForcingRelationGuardProof.project hZ test true w z b X Y P hw hz htX htY htP (.conjL h0)
  have gx := ForcingRelationGuardProof.chain hZ test w z b G P X hw hz hg htP htX hp px
  have gy := ForcingRelationGuardProof.chain hZ test w z b G P Y hw hz hg htP htY hp py
  have gu := apply_transfer_between test w z a f b G R S x X U hx (.conjL (.conjR h0)) (.conjL (.conjR h1)) gx
  have gv := apply_transfer_between test w z a f b G R S y Y V hy (.conjR (.conjR h0)) (.conjR (.conjR h1)) gy
  exact ForcingProofContext.join hZ test w z b G U V Q hw hz hg htU htV (.conjL h1) gu gv

private theorem after_left {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S n x y : Fin 2 → Fin m) (P Q X Y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b)) (htP : Derives Γ (formulaCode w P z b))
    (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w (x 1) (y 1) (n 1)))
    (h0 : Derives Γ (ForcingFormulaDiagram.binaryData 0 w (R 0) (S 0) a f z b (x 0) (y 0) P X Y))
    (hQ : Derives Γ (substituted w (R 1) (S 1) a f z b (n 1) Q))
    (hx : Derives Γ (transferBetween test w z a f b G R S x))
    (hy : Derives Γ (transferBetween test w z a f b G R S y))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) := by
  let E := ForcingFormulaDiagram.binaryBody 0 w (R 1) (S 1) a f z b (x 1) (y 1) Q
  let Δ := Context.add E (raisedContext 2 Γ)
  apply HornBinderRules.eliminate_many 2 E _
    (ForcingFormulaDiagram.binary_output hZ 0 w (R 1) (S 1) a f z b (n 1) (x 1) (y 1) Q hw hc hQ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  exact of_eq (implication_rename test w z b G Q (old 2)).symm
    (at_outputs (HornBinderRules.zf_body 2 hZ E) test
      (old 2 w) (old 2 z) (old 2 a) (old 2 f) (old 2 b) (old 2 G)
      (old 2 ∘ R) (old 2 ∘ S) (old 2 ∘ x) (old 2 ∘ y)
      (old 2 P) (old 2 Q) (old 2 X) (old 2 Y) (slot 2 0) (slot 2 1)
      (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw E))
      (of_eq (empty_rename z (old 2)) (HornBinderRules.under_body 2 hz E))
      (of_eq (formulaCode_rename w G z b (old 2)) (HornBinderRules.under_body 2 hg E))
      (of_eq (formulaCode_rename w P z b (old 2)) (HornBinderRules.under_body 2 htP E))
      (of_eq (ForcingFormulaDiagram.binaryData_rename 0 w (R 0) (S 0) a f z b (x 0) (y 0) P X Y (old 2))
        (HornBinderRules.under_body 2 h0 E)) hE
      (of_eq (transferBetween_rename test w z a f b G R S x (old 2)) (HornBinderRules.under_body 2 hx E))
      (of_eq (transferBetween_rename test w z a f b G R S y (old 2)) (HornBinderRules.under_body 2 hy E))
      (of_eq (implication_rename test w z b G P (old 2)) (HornBinderRules.under_body 2 hp E)))

/-- Consume BOTH actual whole-parent queries. Their FOUR child outputs are
generated/eliminated by the existing mixed-query rule, never supplied. -/
theorem derive_between {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S n x y : Fin 2 → Fin m) (P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b))
    (hc : ∀ i, Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w (x i) (y i) (n i)))
    (hP : Derives Γ (substituted w (R 0) (S 0) a f z b (n 0) P))
    (hQ : Derives Γ (substituted w (R 1) (S 1) a f z b (n 1) Q))
    (hx : Derives Γ (transferBetween test w z a f b G R S x))
    (hy : Derives Γ (transferBetween test w z a f b G R S y))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) := by
  let E := ForcingFormulaDiagram.binaryBody 0 w (R 0) (S 0) a f z b (x 0) (y 0) P
  let Δ := Context.add E (raisedContext 2 Γ)
  apply HornBinderRules.eliminate_many 2 E _
    (ForcingFormulaDiagram.binary_output hZ 0 w (R 0) (S 0) a f z b (n 0) (x 0) (y 0) P hw (hc 0) hP)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  exact of_eq (implication_rename test w z b G Q (old 2)).symm
    (after_left (HornBinderRules.zf_body 2 hZ E) test
      (old 2 w) (old 2 z) (old 2 a) (old 2 f) (old 2 b) (old 2 G)
      (old 2 ∘ R) (old 2 ∘ S) (old 2 ∘ n) (old 2 ∘ x) (old 2 ∘ y)
      (old 2 P) (old 2 Q) (slot 2 0) (slot 2 1)
      (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw E))
      (of_eq (empty_rename z (old 2)) (HornBinderRules.under_body 2 hz E))
      (of_eq (formulaCode_rename w G z b (old 2)) (HornBinderRules.under_body 2 hg E))
      (of_eq (formulaCode_rename w P z b (old 2)) (HornBinderRules.under_body 2
        (SyntaxMixedFormulaJudgment.target_type w (R 0) (S 0) a f z b (n 0) P hP) E))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w (x 1) (y 1) (n 1) (old 2))
        (HornBinderRules.under_body 2 (hc 1) E)) hE
      (of_eq (substituted_rename w (R 1) (S 1) a f z b (n 1) Q (old 2)) (HornBinderRules.under_body 2 hQ E))
      (of_eq (transferBetween_rename test w z a f b G R S x (old 2)) (HornBinderRules.under_body 2 hx E))
      (of_eq (transferBetween_rename test w z a f b G R S y (old 2)) (HornBinderRules.under_body 2 hy E))
      (of_eq (implication_rename test w z b G P (old 2)) (HornBinderRules.under_body 2 hp E)))

theorem derive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S : Fin 2 → Fin m) (n x y P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b))
    (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w x y n))
    (hP : Derives Γ (substituted w (R 0) (S 0) a f z b n P))
    (hQ : Derives Γ (substituted w (R 1) (S 1) a f z b n Q))
    (hx : Derives Γ (transfer test w z a f b G R S x))
    (hy : Derives Γ (transfer test w z a f b G R S y))
    (hp : Derives Γ (implication test w z b G P)) :
    Derives Γ (implication test w z b G Q) :=
  derive_between hZ test w z a f b G R S (fun _ => n) (fun _ => x) (fun _ => y) P Q
    hw hz hg (fun _ => hc) hP hQ hx hy hp

theorem conjunction_between {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S n x y : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b))
    (hc : ∀ i, Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w (x i) (y i) (n i)))
    (hx : Derives Γ (transferBetween test w z a f b G R S x))
    (hy : Derives Γ (transferBetween test w z a f b G R S y)) :
    Derives Γ (transferBetween test w z a f b G R S n) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  apply Derives.impI
  let B := (substituted (old 2 w) (old 2 (R 0)) (old 2 (S 0)) (old 2 a) (old 2 f) (old 2 z) (old 2 b) (old 2 (n 0)) (slot 2 0)).conj
    (substituted (old 2 w) (old 2 (R 1)) (old 2 (S 1)) (old 2 a) (old 2 f) (old 2 z) (old 2 b) (old 2 (n 1)) (slot 2 1))
  let E := implication test (old 2 w) (old 2 z) (old 2 b) (old 2 G) (slot 2 0)
  let Δ := Context.add E (Context.add B (raisedContext 2 Γ))
  have hB : Derives Δ B := .hyp (Or.inr (Or.inl rfl))
  exact derive_between (ZFContext.add (HornBinderRules.zf_body 2 hZ B) E) test
    (old 2 w) (old 2 z) (old 2 a) (old 2 f) (old 2 b) (old 2 G)
    (old 2 ∘ R) (old 2 ∘ S) (old 2 ∘ n) (old 2 ∘ x) (old 2 ∘ y) (slot 2 0) (slot 2 1)
    (.weaken (fun _ h => Or.inr h) (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw B)))
    (.weaken (fun _ h => Or.inr h) (of_eq (empty_rename z (old 2)) (HornBinderRules.under_body 2 hz B)))
    (.weaken (fun _ h => Or.inr h) (of_eq (formulaCode_rename w G z b (old 2)) (HornBinderRules.under_body 2 hg B)))
    (fun i => .weaken (fun _ h => Or.inr h) (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w (x i) (y i) (n i) (old 2))
      (HornBinderRules.under_body 2 (hc i) B)))
    (.conjL hB) (.conjR hB)
    (.weaken (fun _ h => Or.inr h) (of_eq (transferBetween_rename test w z a f b G R S x (old 2)) (HornBinderRules.under_body 2 hx B)))
    (.weaken (fun _ h => Or.inr h) (of_eq (transferBetween_rename test w z a f b G R S y (old 2)) (HornBinderRules.under_body 2 hy B)))
    (.hyp (Or.inl rfl))

/-- The actual AND row in each interpretation supplies both strict compiled
children, so the shared child hypothesis can be applied at their original indices. -/
theorem from_conjunction_compilations {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (leftAtoms rightAtoms : ForcingAtomCode.Templates k) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A B C n x y P Q b G : Fin m) (T S : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w x y n))
    (left : Derives Γ (ForcingCodeRecursion.compiledFor leftAtoms R H w z f j a n P))
    (right : Derives Γ (ForcingCodeRecursion.compiledFor rightAtoms R H w z f j a n Q))
    (hG : Derives Γ (formulaCode w G z b))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem v (r n)) →
      Derives Δ (ForcingCodeRecursion.compiledFor leftAtoms R H (r w) (r z) (r f) (r j) (r a) v X) →
      Derives Δ (ForcingCodeRecursion.compiledFor rightAtoms R H (r w) (r z) (r f) (r j) (r a) v Y) →
      Derives Δ (transferBetween test (r w) (r z) (r a) (r f) (r b) (r G) (r ∘ T) (r ∘ S) (SyntaxAtomSyntax.two X Y))) :
    Derives Γ (transferBetween test w z a f b G T S (SyntaxAtomSyntax.two P Q)) := by
  let out := transferBetween test w z a f b G T S (SyntaxAtomSyntax.two P Q)
  refine ForcingCodeBinary.with_compiled_childrenFor leftAtoms hZ 0 R H w z f j a A B C n P x y
    hw hn hA hB hC head left out ?_
  intro l Δ r X Y hZ₁ carry bounds atX atY leftAnd
  refine ForcingCodeBinary.with_compiled_childrenFor rightAtoms hZ₁ 0 R H (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) (r n) (r Q) (r x) (r y)
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (OrdinalSyntax.ordinal_rename _ r) (carry hn))
    (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
    (of_eq (successor_rename _ _ r) (carry hC))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry head))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ r) (carry right)) (out.rename r) ?_
  intro l₁ Ξ s U V hZ₂ move _ atU atV rightAnd
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hx := child ρ (ρ x) (s X) U hZ₂ pass (move (.conjL bounds))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ s) (move atX)) atU
  have hy := child ρ (ρ y) (s Y) V hZ₂ pass (move (.conjR bounds))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ s) (move atY)) atV
  have shapeL : Derives Ξ (SyntaxLogicalSyntax.binaryCode 0 (ρ w) (s X) (s Y) (ρ P)) :=
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (move (.conjL leftAnd))
  have shapeR : Derives Ξ (SyntaxLogicalSyntax.binaryCode 0 (ρ w) U V (ρ Q)) := .conjL rightAnd
  have joined := conjunction_between hZ₂ test (ρ w) (ρ z) (ρ a) (ρ f) (ρ b) (ρ G)
    (ρ ∘ T) (ρ ∘ S) (SyntaxAtomSyntax.two (ρ P) (ρ Q)) (SyntaxAtomSyntax.two (s X) U) (SyntaxAtomSyntax.two (s Y) V)
    (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
    (fun i => Fin.cases shapeL (fun u => Fin.cases shapeR (fun v => Fin.elim0 v) u) i) hx hy
  have renamed := (transferBetween_rename test w z a f b G T S (SyntaxAtomSyntax.two P Q) ρ).trans
    (congrArg (transferBetween test (ρ w) (ρ z) (ρ a) (ρ f) (ρ b) (ρ G) (ρ ∘ T) (ρ ∘ S))
      (SyntaxAtomSyntax.two_map P Q ρ))
  exact of_eq ((rename_comp out r s).trans renamed).symm joined

/-- Apply the object induction predicate to the two actual compiler outputs. -/
def comparisonAt {m l : Nat} (matrix : Formula (m+2)) (ρ : Fin m → Fin l) (X Y : Fin l) : Formula l :=
  matrix.rename (Fin.lastCases Y (Fin.lastCases X ρ))

theorem comparisonAt_rename {m l p : Nat} (matrix : Formula (m+2)) (ρ : Fin m → Fin l)
    (X Y : Fin l) (r : Fin l → Fin p) :
    (comparisonAt matrix ρ X Y).rename r = comparisonAt matrix (r ∘ ρ) (r X) (r Y) := by
  simp only [comparisonAt, rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
  refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp only [Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- The object matrix is closed under the two original compiler operations
used to normalize binary connectives. The matrix may quantify a changing
condition, background and term table. -/
structure ComparisonRules {k m : Nat} (base : Context m) (matrix : Formula (m+2)) (Reln : Formula (k+2))
    (w a A f j : Fin m) where
  negative : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (X Y P Q : Fin l),
    ZFContext.Evidence Δ →
    (∀ {F}, Derives base F → Derives Δ (F.rename ρ)) →
    Derives Δ (ForcingNegCode.compiled Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X P) →
    Derives Δ (ForcingNegCode.compiled Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) Y Q) →
    Derives Δ (comparisonAt matrix ρ X Y) → Derives Δ (comparisonAt matrix ρ P Q)
  conjunction : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (X X' Y Y' P Q : Fin l),
    ZFContext.Evidence Δ →
    (∀ {F}, Derives base F → Derives Δ (F.rename ρ)) →
    Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (ρ w) X Y P) →
    Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (ρ w) X' Y' Q) →
    Derives Δ (comparisonAt matrix ρ X X') → Derives Δ (comparisonAt matrix ρ Y Y') →
    Derives Δ (comparisonAt matrix ρ P Q)

private theorem with_normalization_pair {l d : Nat} {Γ : Context l} (hZ : ZFContext.Evidence Γ)
    (shape : ∀ {p}, (Fin l → Fin p) → Bool → (Fin d → Fin p) → Formula p)
    (moveShape : ∀ {p q} (r : Fin l → Fin p) (side : Bool) (v : Fin d → Fin p) (s : Fin p → Fin q),
      (shape r side v).rename s = shape (s ∘ r) side (s ∘ v))
    (left : Derives Γ (existsMany d (shape (old d) false (slot d))))
    (right : Derives Γ (existsMany d (shape (old d) true (slot d)))) (out : Formula l)
    (use : ∀ {p} {Δ : Context p} (r : Fin l → Fin p) (u v : Fin d → Fin p), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (shape r false u) → Derives Δ (shape r true v) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ d (fun r v => shape r false v) left out ?_
  intro p Δ r u hZ₁ carry dataL
  have exRight : Derives Δ (existsMany d (shape (old d ∘ r) true (slot d))) :=
    of_eq (by
      rw [existsMany_rename, moveShape]
      have reindex : lift d r ∘ old d = old d ∘ r := funext (lift_old d r)
      have slots : lift d r ∘ slot d = slot d := funext (lift_slot d r)
      rw [reindex, slots]) (carry right)
  refine eliminate_objects hZ₁ d (fun s v => shape (s ∘ r) true v) exRight (out.rename r) ?_
  intro p₁ Ξ s v hZ₂ move dataR
  have pass {F : Formula l} (h : Derives Γ F) : Derives Ξ (F.rename (s ∘ r)) :=
    of_eq (rename_comp F r s) (move (carry h))
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) (s ∘ u) v hZ₂ pass (of_eq (moveShape r false u s) (move dataL)) dataR)

private theorem implication_comparison {k m l : Nat} {base : Context m} {Γ : Context l} (hZ : ZFContext.Evidence Γ)
    {matrix : Formula (m+2)} {Reln : Formula (k+2)} {w a A f j : Fin m}
    (rules : ComparisonRules base matrix Reln w a A f j) (ρ : Fin m → Fin l)
    (baseProof : ∀ {F}, Derives base F → Derives Γ (F.rename ρ))
    (X X' Y Y' P Q : Fin l)
    (left : Derives Γ (ForcingLogicalCode.binary 2 Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X Y P))
    (right : Derives Γ (ForcingLogicalCode.binary 2 Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X' Y' Q))
    (hX : Derives Γ (comparisonAt matrix ρ X X')) (hY : Derives Γ (comparisonAt matrix ρ Y Y')) :
    Derives Γ (comparisonAt matrix ρ P Q) := by
  refine with_normalization_pair hZ (d := 2) (fun r side v =>
    ForcingLogicalCode.implicationData Reln (r (ρ w)) (r (ρ a)) (r (ρ A)) (r (ρ f)) (r (ρ j))
      (r (if side then X' else X)) (r (if side then Y' else Y)) (r (if side then Q else P)) v)
    (fun _ _ _ s => ForcingLogicalCode.implicationData_rename _ _ _ _ _ _ _ _ _ _ s)
    left right (comparisonAt matrix ρ P Q) ?_
  intro p Δ s u v hZ₁ carry dataL dataR
  let r := s ∘ ρ
  have proofAt {F : Formula m} (h : Derives base F) : Derives Δ (F.rename r) :=
    of_eq (rename_comp F ρ s) (carry (baseProof h))
  have pX := of_eq (comparisonAt_rename _ _ _ _ s) (carry hX)
  have pY := of_eq (comparisonAt_rename _ _ _ _ s) (carry hY)
  have negY := rules.negative r (s Y) (s Y') (u 0) (v 0) hZ₁ proofAt (.conjL dataL) (.conjL dataR) pY
  have body := rules.conjunction r (s X) (s X') (u 0) (v 0) (u 1) (v 1) hZ₁ proofAt
    (.conjL (.conjL (.conjR dataL))) (.conjL (.conjL (.conjR dataR))) pX negY
  exact of_eq (comparisonAt_rename _ _ _ _ s).symm
    (rules.negative r (u 1) (v 1) (s P) (s Q) hZ₁ proofAt (.conjR (.conjR dataL)) (.conjR (.conjR dataR)) body)

private theorem disjunction_comparison {k m l : Nat} {base : Context m} {Γ : Context l} (hZ : ZFContext.Evidence Γ)
    {matrix : Formula (m+2)} {Reln : Formula (k+2)} {w a A f j : Fin m}
    (rules : ComparisonRules base matrix Reln w a A f j) (ρ : Fin m → Fin l)
    (baseProof : ∀ {F}, Derives base F → Derives Γ (F.rename ρ))
    (X X' Y Y' P Q : Fin l)
    (left : Derives Γ (ForcingLogicalCode.binary 1 Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X Y P))
    (right : Derives Γ (ForcingLogicalCode.binary 1 Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X' Y' Q))
    (hX : Derives Γ (comparisonAt matrix ρ X X')) (hY : Derives Γ (comparisonAt matrix ρ Y Y')) :
    Derives Γ (comparisonAt matrix ρ P Q) := by
  refine with_normalization_pair hZ (d := 3) (fun r side v =>
    ForcingLogicalCode.disjunctionData Reln (r (ρ w)) (r (ρ a)) (r (ρ A)) (r (ρ f)) (r (ρ j))
      (r (if side then X' else X)) (r (if side then Y' else Y)) (r (if side then Q else P)) v)
    (fun _ _ _ s => ForcingLogicalCode.disjunctionData_rename _ _ _ _ _ _ _ _ _ _ s)
    left right (comparisonAt matrix ρ P Q) ?_
  intro p Δ s u v hZ₁ carry dataL dataR
  let r := s ∘ ρ
  have proofAt {F : Formula m} (h : Derives base F) : Derives Δ (F.rename r) :=
    of_eq (rename_comp F ρ s) (carry (baseProof h))
  have negX := rules.negative r (s X) (s X') (u 0) (v 0) hZ₁ proofAt (.conjL dataL) (.conjL dataR)
    (of_eq (comparisonAt_rename _ _ _ _ s) (carry hX))
  have negY := rules.negative r (s Y) (s Y') (u 1) (v 1) hZ₁ proofAt (.conjL (.conjR dataL)) (.conjL (.conjR dataR))
    (of_eq (comparisonAt_rename _ _ _ _ s) (carry hY))
  have tailL := Derives.conjR (.conjR dataL)
  have tailR := Derives.conjR (.conjR dataR)
  have body := rules.conjunction r (u 0) (v 0) (u 1) (v 1) (u 2) (v 2) hZ₁ proofAt
    (.conjL (.conjL tailL)) (.conjL (.conjL tailR)) negX negY
  exact of_eq (comparisonAt_rename _ _ _ _ s).symm
    (rules.negative r (u 2) (v 2) (s P) (s Q) hZ₁ proofAt (.conjR tailL) (.conjR tailR) body)

/-- Close the comparison on the actual output of any binary constructor. -/
theorem binary_comparison {k m l : Nat} {base : Context m} {Γ : Context l} (hZ : ZFContext.Evidence Γ)
    {matrix : Formula (m+2)} {Reln : Formula (k+2)} {w a A f j : Fin m}
    (rules : ComparisonRules base matrix Reln w a A f j) (ρ : Fin m → Fin l)
    (baseProof : ∀ {F}, Derives base F → Derives Γ (F.rename ρ)) (kind : Fin 4)
    (X X' Y Y' P Q : Fin l)
    (left : Derives Γ (ForcingLogicalCode.binary kind Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X Y P))
    (right : Derives Γ (ForcingLogicalCode.binary kind Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) X' Y' Q))
    (hX : Derives Γ (comparisonAt matrix ρ X X')) (hY : Derives Γ (comparisonAt matrix ρ Y Y')) :
    Derives Γ (comparisonAt matrix ρ P Q) := by
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact rules.conjunction ρ X X' Y Y' P Q hZ baseProof (.conjL left) (.conjL right) hX hY
  · exact disjunction_comparison hZ rules ρ baseProof X X' Y Y' P Q left right hX hY
  · exact implication_comparison hZ rules ρ baseProof X X' Y Y' P Q left right hX hY
  · refine with_normalization_pair hZ (d := 2) (fun r side v =>
      ForcingLogicalCode.biconditionalData Reln (r (ρ w)) (r (ρ a)) (r (ρ A)) (r (ρ f)) (r (ρ j))
        (r (if side then X' else X)) (r (if side then Y' else Y)) (r (if side then Q else P)) v)
      (fun _ _ _ s => ForcingLogicalCode.biconditionalData_rename _ _ _ _ _ _ _ _ _ _ s)
      left right (comparisonAt matrix ρ P Q) ?_
    intro p Δ s u v hZ₁ carry dataL dataR
    let r := s ∘ ρ
    have proofAt {F : Formula m} (h : Derives base F) : Derives Δ (F.rename r) :=
      of_eq (rename_comp F ρ s) (carry (baseProof h))
    have pX := of_eq (comparisonAt_rename _ _ _ _ s) (carry hX)
    have pY := of_eq (comparisonAt_rename _ _ _ _ s) (carry hY)
    have mp := implication_comparison hZ₁ rules r proofAt (s X) (s X') (s Y) (s Y') (u 0) (v 0)
      (.conjL dataL) (.conjL dataR) pX pY
    have mpr := implication_comparison hZ₁ rules r proofAt (s Y) (s Y') (s X) (s X') (u 1) (v 1)
      (.conjL (.conjR dataL)) (.conjL (.conjR dataR)) pY pX
    exact of_eq (comparisonAt_rename _ _ _ _ s).symm
      (rules.conjunction r (u 0) (v 0) (u 1) (v 1) (s P) (s Q) hZ₁ proofAt
        (.conjL (.conjR (.conjR dataL))) (.conjL (.conjR (.conjR dataR))) mp mpr)

/-- Consume both real compiler histories. The premises for the two strict
children are the object induction instances, at the constructor's own indices. -/
theorem from_binary_compilations {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (matrix : Formula (m+2)) (leftAtoms rightAtoms : ForcingAtomCode.Templates k)
    (R : Formula (k+2)) (H : Formula (k+1)) (kind : Fin 4) (w z f j a A B C n x y P Q : Fin m)
    (rules : ComparisonRules Γ matrix R w a A f j)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (left : Derives Γ (ForcingCodeRecursion.compiledFor leftAtoms R H w z f j a n P))
    (right : Derives Γ (ForcingCodeRecursion.compiledFor rightAtoms R H w z f j a n Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem v (r n)) →
      Derives Δ (ForcingCodeRecursion.compiledFor leftAtoms R H (r w) (r z) (r f) (r j) (r a) v X) →
      Derives Δ (ForcingCodeRecursion.compiledFor rightAtoms R H (r w) (r z) (r f) (r j) (r a) v Y) →
      Derives Δ (comparisonAt matrix r X Y)) :
    Derives Γ (comparisonAt matrix id P Q) := by
  let out := comparisonAt matrix id P Q
  refine ForcingCodeBinary.with_compiled_childrenFor leftAtoms hZ kind R H w z f j a A B C n P x y
    hw hn hA hB hC head left out ?_
  intro l Δ r X Y hZ₁ carry bounds atX atY shapeL
  refine ForcingCodeBinary.with_compiled_childrenFor rightAtoms hZ₁ kind R H (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) (r n) (r Q) (r x) (r y)
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (OrdinalSyntax.ordinal_rename _ r) (carry hn))
    (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
    (of_eq (successor_rename _ _ r) (carry hC))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry head))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ r) (carry right)) (out.rename r) ?_
  intro l₁ Ξ s U V hZ₂ move _ atU atV shapeR
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hx := child ρ (ρ x) (s X) U hZ₂ pass (move (.conjL bounds))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ s) (move atX)) atU
  have hy := child ρ (ρ y) (s Y) V hZ₂ pass (move (.conjR bounds))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ s) (move atY)) atV
  exact of_eq ((rename_comp out r s).trans (comparisonAt_rename matrix id P Q ρ)).symm
    (binary_comparison hZ₂ rules ρ pass kind (s X) U (s Y) V (ρ P) (ρ Q)
      (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ s) (move shapeL)) shapeR hx hy)

private def guardedBody {m : Nat} (test : Formula 1) (w z a f X Y : Fin m)
    (guard : Formula (m+4)) : Formula (m+4) :=
  (guard.conj (formulaCode (old 4 w) (slot 4 3) (old 4 z) (slot 4 0))).imp
    ((transferBetween test (old 4 w) (old 4 z) (old 4 a) (old 4 f) (slot 4 0) (slot 4 3)
      (fun _ => slot 4 1) (fun _ => slot 4 2) (SyntaxAtomSyntax.two (old 4 X) (old 4 Y))).conj
      (transferBetween test (old 4 w) (old 4 z) (old 4 a) (old 4 f) (slot 4 0) (slot 4 3)
        (fun _ => slot 4 1) (fun _ => slot 4 2) (SyntaxAtomSyntax.two (old 4 Y) (old 4 X))))

/-- Two-way object comparison, quantified over the proof scope, the two
substitution tables and the local background. The guard specifies admissible
frames for this input environment. -/
def guardedComparison {m : Nat} (test : Formula 1) (w z a f X Y : Fin m)
    (guard : Formula (m+4)) : Formula m :=
  OriginalUniversalBlock.allMany 4 (guardedBody test w z a f X Y guard)

theorem guardedComparison_rename {m l : Nat} (test : Formula 1) (w z a f X Y : Fin m)
    (guard : Formula (m+4)) (r : Fin m → Fin l) :
    (guardedComparison test w z a f X Y guard).rename r =
      guardedComparison test (r w) (r z) (r a) (r f) (r X) (r Y) (guard.rename (lift 4 r)) := by
  simp only [guardedComparison, OriginalUniversalBlock.allMany_rename, guardedBody, Formula.rename,
    formulaCode_rename, transferBetween_rename, Function.comp_def, SyntaxAtomSyntax.two_map, lift_old, lift_slot]

/-- Matrix with the comparison outputs in the last two object slots. -/
def guardedMatrix {m : Nat} (test : Formula 1) (w z a f : Fin m) (guard : Formula (m+4)) : Formula (m+2) :=
  guardedComparison test (old 2 w) (old 2 z) (old 2 a) (old 2 f) (slot 2 0) (slot 2 1)
    (guard.rename (lift 4 (old 2)))

private theorem lift_composition {m l n : Nat} (d : Nat) (r : Fin m → Fin l) (s : Fin l → Fin n) :
    (fun i => lift d s (lift d r i)) = lift d (s ∘ r) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [lift, Formula.liftRen, Fin.lastCases_last]
    · simp only [lift, Formula.liftRen, Fin.lastCases_castSucc]
      exact congrArg Fin.castSucc (congrFun ih j)

theorem guardedMatrix_at {m l : Nat} (test : Formula 1) (w z a f : Fin m) (guard : Formula (m+4))
    (ρ : Fin m → Fin l) (X Y : Fin l) :
    comparisonAt (guardedMatrix test w z a f guard) ρ X Y =
      guardedComparison test (ρ w) (ρ z) (ρ a) (ρ f) X Y (guard.rename (lift 4 ρ)) := by
  let r : Fin (m+2) → Fin l := Fin.lastCases Y (Fin.lastCases X ρ)
  have oldPart (i : Fin m) : r (old 2 i) = ρ i := by
    simp only [r, old, Fin.lastCases_castSucc]
  have firstPart : r (slot 2 0) = X := by
    change r (Fin.last m).castSucc = X
    simp only [r, Fin.lastCases_castSucc, Fin.lastCases_last]
  have secondPart : r (slot 2 1) = Y := by
    change r (Fin.last (m+1)) = Y
    simp only [r, Fin.lastCases_last]
  have table : r ∘ old 2 = ρ := funext oldPart
  change (guardedMatrix test w z a f guard).rename r = _
  simp only [guardedMatrix, guardedComparison_rename, oldPart, firstPart, secondPart,
    rename_comp, lift_composition, table]

theorem guardedComparison_at {m : Nat} {Γ : Context m} (test : Formula 1) (w z a f X Y : Fin m)
    (guard : Formula (m+4)) (env : Fin 4 → Fin m)
    (eligible : Derives Γ (guard.rename (assign 4 env)))
    (background : Derives Γ (formulaCode w (env 3) z (env 0)))
    (both : Derives Γ (guardedComparison test w z a f X Y guard)) :
    Derives Γ ((transferBetween test w z a f (env 0) (env 3)
      (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two X Y)).conj
      (transferBetween test w z a f (env 0) (env 3)
        (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two Y X))) := by
  have all := OriginalUniversalBlock.at_many 4 (guardedBody test w z a f X Y guard) env both
  refine .impE ?_ (.conjI eligible background)
  exact of_eq (by simp only [guardedBody, Formula.rename, formulaCode_rename, transferBetween_rename,
    Function.comp_def, SyntaxAtomSyntax.two_map, assign_old, assign_slot]) all

theorem guardedComparison_intro {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (w z a f X Y : Fin m) (guard : Formula (m+4))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (env : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ ((guard.rename (lift 4 r)).rename (assign 4 env)) →
      Derives Δ (formulaCode (r w) (env 3) (r z) (env 0)) →
      Derives Δ ((transferBetween test (r w) (r z) (r a) (r f) (env 0) (env 3)
        (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two (r X) (r Y))).conj
        (transferBetween test (r w) (r z) (r a) (r f) (env 0) (env 3)
          (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two (r Y) (r X))))) :
    Derives Γ (guardedComparison test w z a f X Y guard) := by
  apply OriginalUniversalBlock.intro_many 4
  apply Derives.impI
  let r := old (m := m) 4
  let env := slot (m := m) 4
  let B := guard.conj (formulaCode (r w) (env 3) (r z) (env 0))
  let Δ := Context.add B (raisedContext 4 Γ)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hZ₁ := HornBinderRules.zf_body 4 hZ B
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ (F.rename r) := HornBinderRules.under_body 4 h B
  have assign_frame : assign 4 env ∘ lift 4 r = id := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change assign 4 env (lift 4 r ((slot (m := m) 4) 3)) = (slot (m := m) 4) 3
      rw [lift_slot, assign_slot]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change assign 4 env (lift 4 r ((slot (m := m) 4) 2)) = (slot (m := m) 4) 2
      rw [lift_slot, assign_slot]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change assign 4 env (lift 4 r ((slot (m := m) 4) 1)) = (slot (m := m) 4) 1
      rw [lift_slot, assign_slot]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change assign 4 env (lift 4 r ((slot (m := m) 4) 0)) = (slot (m := m) 4) 0
      rw [lift_slot, assign_slot]
    · change assign 4 env (lift 4 r (old 4 i)) = old 4 i
      rw [lift_old, assign_old]
  have eligible : Derives Δ ((guard.rename (lift 4 r)).rename (assign 4 env)) := by
    rw [rename_comp]
    change Derives Δ (guard.rename (assign 4 env ∘ lift 4 r))
    rw [assign_frame, Reverse.source_rename_id]
    exact .conjL hB
  exact use r env hZ₁ carry eligible (.conjR hB)

theorem guardedComparison_symm {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (w z a f X Y : Fin m) (guard : Formula (m+4))
    (h : Derives Γ (guardedComparison test w z a f X Y guard)) :
    Derives Γ (guardedComparison test w z a f Y X guard) := by
  apply guardedComparison_intro hZ
  intro l Δ r env _ carry eligible background
  have paired := guardedComparison_at test (r w) (r z) (r a) (r f) (r X) (r Y)
    (guard.rename (lift 4 r)) env eligible background
    (of_eq (guardedComparison_rename _ _ _ _ _ _ _ _ r) (carry h))
  exact .conjI (.conjR paired) (.conjL paired)

theorem guardedComparison_conjunction {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (w z a f X X' Y Y' P Q : Fin m) (guard : Formula (m+4))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (left : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w X Y P))
    (right : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w X' Y' Q))
    (childX : Derives Γ (guardedComparison test w z a f X X' guard))
    (childY : Derives Γ (guardedComparison test w z a f Y Y' guard)) :
    Derives Γ (guardedComparison test w z a f P Q guard) := by
  apply guardedComparison_intro hZ
  intro l Δ r env hZ₁ carry eligible background
  have atChild (U V : Fin m) (p : Derives Γ (guardedComparison test w z a f U V guard)) :=
    guardedComparison_at test (r w) (r z) (r a) (r f) (r U) (r V) (guard.rename (lift 4 r)) env
      eligible background (of_eq (guardedComparison_rename _ _ _ _ _ _ _ _ r) (carry p))
  have u := atChild X X' childX
  have v := atChild Y Y' childY
  have left₁ := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry left)
  have right₁ := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry right)
  have join (P₁ P₂ X₁ X₂ Y₁ Y₂ : Fin l)
      (h₁ : Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) X₁ Y₁ P₁))
      (h₂ : Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) X₂ Y₂ P₂))
      (hX : Derives Δ (transferBetween test (r w) (r z) (r a) (r f) (env 0) (env 3)
        (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two X₁ X₂)))
      (hY : Derives Δ (transferBetween test (r w) (r z) (r a) (r f) (env 0) (env 3)
        (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two Y₁ Y₂))) :=
    conjunction_between hZ₁ test (r w) (r z) (r a) (r f) (env 0) (env 3)
      (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two P₁ P₂) (SyntaxAtomSyntax.two X₁ X₂)
      (SyntaxAtomSyntax.two Y₁ Y₂) (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
      background (fun i => Fin.cases h₁ (fun j => Fin.cases h₂ (fun h => Fin.elim0 h) j) i) hX hY
  exact .conjI (join (r P) (r Q) (r X) (r X') (r Y) (r Y') left₁ right₁ (.conjL u) (.conjL v))
    (join (r Q) (r P) (r X') (r X) (r Y') (r Y) right₁ left₁ (.conjR u) (.conjR v))

/-- Instantiate binary normalization with the quantified comparison on
admissible frames. The remaining closure is the change of frame at a negative
subquery. -/
theorem guardedRules {k m : Nat} {Γ : Context m} (test : Formula 1)
    (R : Formula (k+2)) (w z a A f j : Fin m) (guard : Formula (m+4))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (negative : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y P Q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) X P) →
      Derives Δ (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) Y Q) →
      Derives Δ (guardedComparison test (r w) (r z) (r a) (r f) X Y (guard.rename (lift 4 r))) →
      Derives Δ (guardedComparison test (r w) (r z) (r a) (r f) P Q (guard.rename (lift 4 r)))) :
    ComparisonRules Γ (guardedMatrix test w z a f guard) R w a A f j := by
  constructor
  · intro l Δ r X Y P Q hZ carry left right child
    exact of_eq (guardedMatrix_at test w z a f guard r P Q).symm
      (negative r X Y P Q hZ carry left right (of_eq (guardedMatrix_at test w z a f guard r X Y) child))
  · intro l Δ r X X' Y Y' P Q hZ carry left right childX childY
    exact of_eq (guardedMatrix_at test w z a f guard r P Q).symm
      (guardedComparison_conjunction hZ test (r w) (r z) (r a) (r f) X X' Y Y' P Q (guard.rename (lift 4 r))
        (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz)) left right
        (of_eq (guardedMatrix_at test w z a f guard r X X') childX)
        (of_eq (guardedMatrix_at test w z a f guard r Y Y') childY))

theorem conjunction {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z a f b G : Fin m) (R S : Fin 2 → Fin m) (n x y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b))
    (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w x y n))
    (hx : Derives Γ (transfer test w z a f b G R S x))
    (hy : Derives Γ (transfer test w z a f b G R S y)) :
    Derives Γ (transfer test w z a f b G R S n) :=
  conjunction_between hZ test w z a f b G R S (fun _ => n) (fun _ => x) (fun _ => y)
    hw hz hg (fun _ => hc) hx hy

private theorem compiled_conjunction {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Source.Formula (k+2)) (Dom : Source.Formula (k+1))
    (w z f j a A B C n c x y cx cy : Fin m)
    (hi : Derives Γ (ForcingCodeBinary.input 0 Reln Dom w z f j a A B C n c x y cx cy)) :
    Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w cx cy c) :=
  .conjL (ForcingCodeBinary.binary hZ 0 Reln Dom w z f j a A B C n c x y cx cy
    (.conjL hi) (.conjL (.conjR hi)) (.conjL (.conjR (.conjR hi)))
    (.conjL (.conjR (.conjR (.conjR hi)))) (.conjL (.conjR (.conjR (.conjR (.conjR hi)))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi)))))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))))
    (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi)))))))))

/-- Compare the original conjunction output with the conjunction of the two
transported formulas. The ambient AND is read from the original compilation. -/
theorem source_step_between {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (Reln : Source.Formula (k+2)) (Dom : Source.Formula (k+1))
    (w z f j a A B C n c x y cx cy c' cx' cy' b G : Fin m) (R S : Fin 2 → Fin m)
    (hz : Derives Γ (empty z)) (hg : Derives Γ (formulaCode w G z b))
    (hi : Derives Γ (ForcingCodeBinary.input 0 Reln Dom w z f j a A B C n c x y cx cy))
    (other : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w cx' cy' c'))
    (hx : Derives Γ (transferBetween test w z a f b G R S (SyntaxAtomSyntax.two cx cx')))
    (hy : Derives Γ (transferBetween test w z a f b G R S (SyntaxAtomSyntax.two cy cy'))) :
    Derives Γ (transferBetween test w z a f b G R S (SyntaxAtomSyntax.two c c')) :=
  conjunction_between hZ test w z a f b G R S (SyntaxAtomSyntax.two c c')
    (SyntaxAtomSyntax.two cx cx') (SyntaxAtomSyntax.two cy cy') (.conjL hi) hz hg
    (fun i => Fin.cases (compiled_conjunction hZ Reln Dom w z f j a A B C n c x y cx cy hi)
      (fun j => Fin.cases other (fun u => Fin.elim0 u) j) i) hx hy

theorem source_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (Reln : Source.Formula (k+2)) (Dom : Source.Formula (k+1))
    (w z f j a A B C n c x y cx cy b G : Fin m) (R S : Fin 2 → Fin m)
    (hz : Derives Γ (empty z)) (hg : Derives Γ (formulaCode w G z b))
    (hi : Derives Γ (ForcingCodeBinary.input 0 Reln Dom w z f j a A B C n c x y cx cy))
    (hx : Derives Γ (transfer test w z a f b G R S cx))
    (hy : Derives Γ (transfer test w z a f b G R S cy)) :
    Derives Γ (transfer test w z a f b G R S c) :=
  conjunction hZ test w z a f b G R S c cx cy (.conjL hi) hz hg
    (compiled_conjunction hZ Reln Dom w z f j a A B C n c x y cx cy hi) hx hy

def sentence {k m} (target : Bool) (Reln : Source.Formula (k+2)) (Dom : Source.Formula (k+1))
    (w z f j a A B C n c x y cx cy b G : Fin m) (R S : Fin 2 → Fin m) : Source.Sentence :=
  ((empty z).imp ((formulaCode w G z b).imp
    ((ForcingCodeBinary.input 0 Reln Dom w z f j a A B C n c x y cx cy).imp
      ((transfer (OriginalAxiomCodeTest.test target) w z a f b G R S cx).imp
        ((transfer (OriginalAxiomCodeTest.test target) w z a f b G R S cy).imp
          (transfer (OriginalAxiomCodeTest.test target) w z a f b G R S c)))))).close

theorem kernel_certificate {k m} (target : Bool) (Reln : Source.Formula (k+2)) (Dom : Source.Formula (k+1))
    (w z f j a A B C n c x y cx cy b G : Fin m) (R S : Fin 2 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (sentence target Reln Dom w z f j a A B C n c x y cx cy b G R S)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  exact source_step (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add
    (ZFContext.add (ZFContext.source_ZF m) _) _) _) _) _) (OriginalAxiomCodeTest.test target)
    Reln Dom w z f j a A B C n c x y cx cy b G R S
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (.hyp (Or.inr (Or.inr (Or.inl rfl))))
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

end PPAC.Migration.ForcingConjunctionMono
