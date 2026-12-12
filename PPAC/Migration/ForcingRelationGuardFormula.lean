import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingRelationImages
import PPAC.Migration.ForcingBinderFormula
import PPAC.Migration.NativeProofQuotation

/-! Full formula cancellation for the ACTUAL original guard route from
SAME bare R source versus the generated argument-table route. The existing
all-internal formula cancellation and identity proofs are reused. No new
formula induction, checker, recursor or forcing truth premise is added. -/
namespace PPAC.Migration.ForcingRelationGuardFormula
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation path {m l} (w z f t c d B F V K B0 D n u v y : Fin m) via ρ :=
  ⟪SyntaxMixedFormulaJudgmentSyntax.substituted(w, B, F, z, f, t, f, n, u)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, V, K, t, f, c, d, u, v)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, B0, D, z, f, c, d, n, y)⟫

model_hypotheses guardSubstitutionComparison :=
  (h0 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B F z f t g n u))
  (h1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w V K t g c d u v))
  (h2 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B0 D z f c d n y))
  (compare : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {A : Formula m}, Derives Γ A → Derives Δ (A.rename r)) →
    ∀ x p q a : Fin l,
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r B) (r F) (r z) (r f) (r t) (r g) x p) →
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r V) (r K) (r t) (r g) (r c) (r d) p q) →
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r B0) (r D) (r z) (r f) (r c) (r d) x a) →
    Derives Δ (.equal q a))


/-- Compare an actual two-step mixed substitution against a direct one.
The intermediate scopes may differ from the source scopes. The existing
formula cancellation consumes the three actual queries and the term proof. -/
model_theorem compare_queries {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f t g c d B F V K B0 D n u v y : Fin m)
    (hw : Derives Γ (omega w)) (hzW : Derives Γ (.mem z w)) (hf : Derives Γ (.mem f w))
    ⟪guardSubstitutionComparison⟫ :
    Derives Γ (.equal v y) := by
  apply ForcingQueryComposition.cancel_two_instantiation_steps hZ w d z f t g c B F V K B0 D
    n u v y hw h0 h1 h2
  intro l Δ r x p q a zf carry first second direct
  exact compare r zf carry x p q a first second direct

private theorem compare_paths {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f t c d B F V K B0 D n u v y : Fin m)
    (hw : Derives Γ (omega w)) (hzW : Derives Γ (.mem z w)) (hf : Derives Γ (.mem f w))
    (hP : Derives Γ (path w z f t c d B F V K B0 D n u v y))
    (compare : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {A : Formula m}, Derives Γ A → Derives Δ (A.rename r)) →
      ∀ x p q a : Fin l,
      Derives Δ (ForcingRelationImages.guardPath (r w) (r z) (r f) (r t) (r c) (r d)
        (r B) (r F) (r V) (r K) (r B0) (r D) x p q a) → Derives Δ (.equal q a)) :
    Derives Γ (.equal v y) := by
  exact compare_queries hZ w z f t f c d B F V K B0 D n u v y hw hzW hf
    (.conjL hP) (.conjL (.conjR hP)) (.conjR (.conjR hP))
    (fun r hz carry x p q a h0 h1 h2 => compare r hz carry x p q a (.conjI h0 (.conjI h1 h2)))

/-- Turn the supplied comparison of actual term queries into the actual
direct substitution of the same formula. The direct output is generated.
The initial bound scope can be any internal natural. -/
theorem to_direct_at_scope {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f t c d B F V K B0 D n u v : Fin m)
    (hw : Derives Γ (omega w)) (hzW : Derives Γ (.mem z w)) (hf : Derives Γ (.mem f w))
    (hB0 : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z c d B0))
    (hD : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f c d D))
    (h0 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B F z f t f n u))
    (h1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w V K t f c d u v))
    (compare : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {A : Formula m}, Derives Γ A → Derives Δ (A.rename r)) →
      ∀ x p q a : Fin l,
      Derives Δ (ForcingRelationImages.guardPath (r w) (r z) (r f) (r t) (r c) (r d)
        (r B) (r F) (r V) (r K) (r B0) (r D) x p q a) → Derives Δ (.equal q a)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B0 D z f c d n v) := by
  let out := SyntaxMixedFormulaJudgmentSyntax.substituted w B0 D z f c d n v
  have ht := SyntaxMixedFormulaJudgmentTyping.source_type hZ w B F z f t f n u hw h0
  have existsDirect := SyntaxMixedFormulaOutputInduction.actual_exists hZ w B0 D z f c d n hw
    (.conjI ht (.conjI hB0 hD))
  refine NativeProofQuotation.eliminate_objects hZ 1 (fun r q =>
    SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r B0) (r D) (r z) (r f) (r c) (r d) (r n) (q 0))
    existsDirect out ?_
  intro l Δ r q hZ1 lift hCandidate
  have h01 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w B F z f t f n u r) (lift h0)
  have h11 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w V K t f c d u v r) (lift h1)
  have hEq := compare_paths hZ1 (r w) (r z) (r f) (r t) (r c) (r d) (r B) (r F) (r V) (r K)
    (r B0) (r D) (r n) (r u) (r v) (q 0) (of_eq (omega_rename w r) (lift hw))
    (lift hzW) (lift hf) (.conjI h01 (.conjI h11 hCandidate)) (by
      intro l' Δ' s hZ2 lift2 x p q a hPath
      exact compare (s ∘ r) hZ2
        (fun h => of_eq (SourceAlgebra.rename_comp _ r s) (lift2 (lift h))) x p q a hPath)
  exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w B0 D z f c d n v r).symm
    (SyntaxMixedFormulaJudgmentSubst.subst_q (r w) (r B0) (r D) (r z) (r f) (r c) (r d)
      (r n) (q 0) (r v) (eq_symm hEq) hCandidate)

end PPAC.Migration.ForcingRelationGuardFormula
