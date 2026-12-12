import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.ForcingSchemaSeparation

/-! Composition lemmas shared by the source proof induction and the coded
Henkin model. Both readers use the same original formula-substitution proofs. -/
namespace PPAC.Migration.ForcingQueryComposition
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open NativeProofQuotation (eliminate_objects)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem direct_query_of_term_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f B F z b L R T S D E raw placed output : Fin m) (hw : Derives Γ (omega w))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D E))
    (first : Derives Γ (substituted w L R a f B F raw placed))
    (second : Derives Γ (substituted w T S B F z b placed output))
    (term : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y v q : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r L) (r R) (r a) (r f) (r B) (r F) x y) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r T) (r S) (r B) (r F) (r z) (r b) y v) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r D) (r E) (r a) (r f) (r z) (r b) x q) →
      Derives Δ (.equal v q)) : Derives Γ (substituted w D E a f z b raw output) := by
  let out := substituted w D E a f z b raw output
  have typed := SyntaxMixedFormulaJudgmentTyping.source_type hZ _ _ _ _ _ _ _ _ _ hw first
  refine eliminate_objects hZ 1 (fun r v => substituted (r w) (r D) (r E) (r a) (r f)
    (r z) (r b) (r raw) (v 0)) (SyntaxMixedFormulaOutputInduction.actual_exists hZ _ _ _ _ _ _ _ _ hw
      (.conjI typed tables)) out ?_
  intro l Δ r v zf move direct
  move_facts move with [first => h₀ : substituted_rename, second => h₁ : substituted_rename, hw => omega']
  have same : Derives Δ (.equal (r output) (v 0)) := by
    refine cancel_two_instantiation_steps zf (r w) (r b) (r a) (r f) (r B) (r F) (r z)
      (r L) (r R) (r T) (r S) (r D) (r E)
      (r raw) (r placed) (r output) (v 0) omega' h₀ h₁ direct ?_
    intro k Ξ s x y result other zf₁ up term₀ term₁ term₂
    let e := s ∘ r
    have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
    exact term e x y result other zf₁ pass term₀ term₁ term₂
  exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm (SyntaxMixedFormulaJudgmentSubst.subst_q
    (r w) (r D) (r E) (r a) (r f) (r z) (r b) (r raw) (v 0) (r output) (eq_symm same) direct)

theorem separation_direct_filter_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a sourceNames f B selected condition source : Fin m}
    (row : ForcingSchemaSeparation.Relocated Γ w z a sourceNames f B selected condition source)
    (b T S raw placed output : Fin m)
    (bound : ForcingSchemaSeparation.Column Γ w a B z b row.identity T)
    (free : ForcingSchemaSeparation.Column Γ w f B z b row.free T) (hw : Derives Γ (omega w))
    (first : Derives Γ (substituted w row.left row.right a f B z raw placed))
    (second : Derives Γ (substituted w T S B z z b placed output)) :
    Derives Γ (substituted w bound.direct free.direct a f z b raw output) := by
  refine direct_query_of_term_outputs hZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    (.conjI (SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR bound.data)))
      (SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR free.data)))) first second ?_
  intro l Δ e x y result other zf pass term₀ term₁ term₂
  exact ForcingSchemaSeparation.relocated_term_outputs zf (row.map e pass) (e b) (e T) (e S) x y result other
    (bound.map e pass) (free.map e pass) (of_eq (omega_rename _ e) (pass hw)) term₀ term₁ term₂

/-- Read the raw, pre-rename body on the compact argument list of the
original schema. Its free column is the same column as the wide query. -/
theorem separation_direct_schema_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b graph J I freeGraph T S raw wide output : Fin m)
    (bound : ForcingSchemaSeparation.Column Γ w a A z b graph T) (hw : Derives Γ (omega w))
    (bm : Derives Γ (SyntaxMapCodeSyntax.encoded w graph a A J)) (fm : Derives Γ (SyntaxMapCodeSyntax.encoded w freeGraph f f I))
    (diag : Derives Γ (SyntaxRenameTermIdentity.diagonal freeGraph))
    (first : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f raw wide))
    (second : Derives Γ (substituted w T S A f z b wide output)) :
    Derives Γ (substituted w bound.direct S a f z b raw output) := by
  let out := substituted w bound.direct S a f z b raw output
  refine eliminate_objects hZ 2 (fun r v => IndexTermImageCodeSyntax.environment (r w) (r J) (r I) (v 0) (v 1)
    (r a) (r f) (r A) (r f)) (IndexTermImageEnvironment.exists_environment hZ w J I a f A f hw
      (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ bm) (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ fm)) out ?_
  intro l Δ r v zf move env
  have omega' := of_eq (omega_rename _ r) (move hw)
  have placed := IndexFormulaRenameInduction.forward zf (r w) (r J) (r I) (v 0) (v 1) (r a) (r f) (r A) (r f)
    (r raw) (r wide) omega' env (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (move first))
  have query := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move second)
  have freeTyped := Derives.conjR (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))
  refine of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm ?_
  refine direct_query_of_term_outputs zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega'
    (.conjI (SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR (bound.map r move).data))) freeTyped) placed query ?_
  intro k Ξ s x y actual direct zf₁ up term₀ term₁ term₂
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  exact ForcingSchemaSeparation.schema_term_outputs zf₁ (e w) (e z) (e a) (e A) (e f) (e b) (e graph)
    (e J) (e I) (e freeGraph) (s (v 0)) (s (v 1)) (e T) (e S) x y actual direct (bound.map e pass)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (pass bm))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (pass fm)) (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ e) (pass diag))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ s) (up env)) term₀ term₁ term₂

end PPAC.Migration.ForcingQueryComposition
