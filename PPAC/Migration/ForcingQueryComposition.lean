import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingBinderFormula
import PPAC.Migration.ForcingFormulaInduction
import PPAC.Migration.Internal.IndexFormulaRenameInduction
import PPAC.Migration.Internal.SyntaxIdentityInduction
import PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction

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

def reifyFour {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem with_reification_identity {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z A J : Fin m) (hw : Derives Γ (omega w)) (hA : Derives Γ (.mem A w))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (I U V : Fin l),
      ZFContext.Evidence Δ → (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r A) I) →
      Derives Δ (IndexTermImageCodeSyntax.environment (r w) I (r J) U V (r A) (r z) (r A) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r i => SyntaxIdentityMapSyntax.identityCode (r w) (r A) (i 0))
    (SyntaxIdentityCode.exists_code hZ w A hw hA) out ?_
  intro l Δ r i hZ1 lift hI
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have he := IndexTermImageEnvironment.exists_environment hZ1 (r w) (i 0) (r J) (r A) (r z) (r A) (r z)
    hw1 (SyntaxIdentityCode.map_code _ _ _ hI) (SyntaxIdentityCode.map_code _ _ _ hJ1)
  refine eliminate_objects hZ1 2 (fun s uv => IndexTermImageCodeSyntax.environment
    (s (r w)) (s (i 0)) (s (r J)) (uv 0) (uv 1) (s (r A)) (s (r z)) (s (r A)) (s (r z))) he (out.rename r) ?_
  intro l1 Δ1 s uv hZ2 move hEnv
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename (s ∘ r)) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use (s ∘ r) (s (i 0)) (uv 0) (uv 1) hZ2 carry
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hI)) hEnv)

-- The existing three-step cancellation also compares two substitutions
-- with a direct one. The final identity table is constructed internally.
theorem cancel_two_instantiation_steps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a₀ b₀ a₁ b₁ a₂ R₀ S₀ R₁ S₁ R₂ S₂ n u t o : Fin m)
    (hw : Derives Γ (omega w))
    (h0 : Derives Γ (substituted w R₀ S₀ a₀ b₀ a₁ b₁ n u))
    (h1 : Derives Γ (substituted w R₁ S₁ a₁ b₁ a₂ z u t))
    (h2 : Derives Γ (substituted w R₂ S₂ a₀ b₀ a₂ z n o))
    (term : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y v q : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r R₀) (r S₀) (r a₀) (r b₀) (r a₁) (r b₁) x y) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r R₁) (r S₁) (r a₁) (r b₁) (r a₂) (r z) y v) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r R₂) (r S₂) (r a₀) (r b₀) (r a₂) (r z) x q) →
      Derives Δ (.equal v q)) : Derives Γ (.equal t o) := by
  let out := Formula.equal t o
  have scopes := Derives.conjR (FormulaCodeProperties.guards w t a₂ z
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ h1))
  have ha₂ := Derives.conjL scopes
  refine eliminate_objects hZ 1 (fun r j => SyntaxIdentityMapSyntax.identityCode (r w) (r z) (j 0))
    (SyntaxIdentityCode.exists_code hZ w z hw (.conjR scopes)) out ?_
  intro l Δ r j hZ1 lift hJ
  refine with_reification_identity hZ1 (r w) (r z) (r a₂) (j 0) (of_eq (omega_rename _ r) (lift hw))
    (lift ha₂) hJ (out.rename r) ?_
  intro l1 Δ1 s I U V hZ2 move hI hEnv
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  let J := s (j 0)
  have hJ2 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ)
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h1))
  have hSelf := SyntaxIdentityInduction.reflexive hZ2 (e w) I J (e a₂) (e z) (e t) hw2 hI hJ2 hType
  have hId := IndexFormulaRenameInduction.forward hZ2 (e w) I J U V (e a₂) (e z) (e a₂) (e z) (e t) (e t)
    hw2 hEnv hSelf
  let a := reifyFour (e a₀) (e a₁) (e a₂) (e a₂)
  let b := reifyFour (e b₀) (e b₁) (e z) (e z)
  let R := reifyFour (e R₀) (e R₁) U (e R₂)
  let S := reifyFour (e S₀) (e S₁) V (e S₂)
  have hd : Derives Δ1 (ForcingTermDiagram.diagram (e w) a b R S) := by
    apply OriginalUniversalBlock.intro_many 5
    apply Derives.impI
    let v := old (m := l1) 5
    let x := slot (m := l1) 5
    let B := (ForcingTermDiagram.step (v (e w)) (v ∘ a) (v ∘ b) (v ∘ R) (v ∘ S) 0 (x 0) (x 1)).conj
      ((ForcingTermDiagram.step (v (e w)) (v ∘ a) (v ∘ b) (v ∘ R) (v ∘ S) 1 (x 1) (x 2)).conj
        ((ForcingTermDiagram.step (v (e w)) (v ∘ a) (v ∘ b) (v ∘ R) (v ∘ S) 2 (x 2) (x 3)).conj
          (ForcingTermDiagram.step (v (e w)) (v ∘ a) (v ∘ b) (v ∘ R) (v ∘ S) 3 (x 0) (x 4))))
    let Δ2 := Context.add B (raisedContext 5 Δ1)
    change Derives Δ2 (.equal (x 3) (x 4))
    have hB : Derives Δ2 B := .hyp (Or.inl rfl)
    have up {F : Formula l1} (hF : Derives Δ1 F) := HornBinderRules.under_body 5 hF B
    have lift2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename (v ∘ e)) :=
      of_eq (SourceAlgebra.rename_comp F e v) (up (carry hF))
    let hZ3 := HornBinderRules.zf_body 5 hZ2 B
    have he := ForcingBinderFormula.identity_term_output hZ3 (v (e w)) (v (e a₂)) (v (e z))
      (v I) (v J) (v U) (v V) (x 2) (x 3)
      (of_eq (omega_rename _ v) (up hw2))
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ v) (up hI))
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ v) (up hJ2))
      (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ v) (up hEnv))
      (.conjL (.conjR (.conjR hB)))
    exact eq_trans (eq_symm he) (term (v ∘ e) (x 0) (x 1) (x 2) (x 4) hZ3 lift2
      (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (ForcingFormulaInduction.cancel hZ2 (e w) a b R S (e n) (e u) (e t) (e t) (e o) hw2 hd
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h0))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h1)) hId
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h2)))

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
  have h₀ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move first)
  have h₁ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move second)
  have omega' := of_eq (omega_rename _ r) (move hw)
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
