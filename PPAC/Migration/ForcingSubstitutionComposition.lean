import PPAC.Migration.ProofTransport
import PPAC.Migration.NativeProofQuotation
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
  move_facts lift with [hw => hw1, hJ => hJ1 : SyntaxIdentityMapSyntax.identityCode_rename]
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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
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

end PPAC.Migration.ForcingQueryComposition
