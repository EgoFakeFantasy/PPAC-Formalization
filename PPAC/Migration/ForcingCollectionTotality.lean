import PPAC.Migration.ForcingCollectionFamilyOpening
import PPAC.Migration.ForcingCollectionBinder
import PPAC.Migration.ForcingCollectionPrefix

namespace PPAC.Migration.ForcingCollectionTotality
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename)
open ForcingFreshParentOpening (quantifiedData quantifiedData_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
open ForcingFilterAssignment (pointEquation filteredEquation)
open ForcingCollectionGround (DomainImplication)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test := OriginalAxiomCodeTest.test false

/-- Open a universal using the supplied fresh index. Its source table may have
a different length from the table of the other universal at that index. -/
private theorem with_input {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a b table nil raw child Q one scope term : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (oneZ : Derives Γ (successor one z)) (big : Derives Γ (successor scope b))
    (variableCode : Derives Γ (SyntaxVariableSyntax.code false w z term))
    (typed : Derives Γ (SyntaxTermSyntax.term w z scope term))
    (head : Derives Γ (singleCode 9 w child raw))
    (actual : Derives Γ (substituted w table nil a z z b raw Q))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (alpha : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingFreshParentOpening.quantifiedInput true (r w) (r z) (r a) (r z) alpha (r b) (r one) (r scope)
        (r term) (r table) (r nil) (r raw) (r child) (r Q)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  refine InternalProofTemplates.eliminate_successor zf w a hw (.conjL (.conjL lists)) out ?_
  intro l Δ r alpha zf₁ lift succ_
  have input : Derives Δ (ForcingFreshParentOpening.quantifiedInput true (r w) (r z) (r a) (r z)
      alpha (r b) (r one) (r scope) (r term) (r table) (r nil) (r raw) (r child) (r Q)) :=
    .conjI (of_eq (omega_rename _ r) (lift hw)) (.conjI (of_eq (empty_rename _ r) (lift hz))
      (.conjI succ_ (.conjI (of_eq (successor_rename _ _ r) (lift oneZ))
        (.conjI (of_eq (successor_rename _ _ r) (lift big))
          (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift variableCode))
            (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift typed))
              (.conjI (of_eq (singleCode_rename _ _ _ _ r) (lift head))
                (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift actual)))))))))
  exact use r alpha zf₁ lift input

private theorem with_index {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a b table nil raw child Q one scope term : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (oneZ : Derives Γ (successor one z)) (big : Derives Γ (successor scope b))
    (variableCode : Derives Γ (SyntaxVariableSyntax.code false w z term))
    (typed : Derives Γ (SyntaxTermSyntax.term w z scope term))
    (head : Derives Γ (singleCode 9 w child raw))
    (actual : Derives Γ (substituted w table nil a z z b raw Q))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (alpha : Fin l)
      (images : Fin 10 → Fin l) (outputs : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (quantifiedData true (r w) (r z) (r a) (r z) alpha (r b) (r one) (r scope) (r term)
        (r table) (r nil) (r raw) (r child) (r Q) images outputs) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_input zf w z a b table nil raw child Q one scope term hw hz oneZ big variableCode typed head actual out ?_
  intro l Δ r alpha zf₁ lift input
  refine eliminate_objects zf₁ 10 (fun s v => ForcingFreshParentOpening.quantifiedAtImages true
    (s (r w)) (s (r z)) (s (r a)) (s (r z)) (s alpha) (s (r b)) (s (r one)) (s (r scope)) (s (r term))
    (s (r table)) (s (r nil)) (s (r raw)) (s (r child)) (s (r Q)) v)
    (ForcingFreshParentOpening.produce_quantified zf₁ true _ _ _ _ _ _ _ _ _ _ _ _ _ _ input) (out.rename r) ?_
  intro k Ξ s v zf₂ step produced
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (lift h))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 9 (fun t u => quantifiedData true (t (e w)) (t (e z)) (t (e a)) (t (e z))
    (t (s alpha)) (t (e b)) (t (e one)) (t (e scope)) (t (e term)) (t (e table)) (t (e nil))
    (t (e raw)) (t (e child)) (t (e Q)) (t ∘ v) u) produced (out.rename e) ?_
  intro j Ω t u zf₃ up opened
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) (t (s alpha)) (t ∘ v) u zf₃
    (fun h => of_eq (rename_comp _ e t) (up (pass h))) opened)

private theorem with_shared_index {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a b table nil raw child Q one scope term : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (oneZ : Derives Γ (successor one z)) (big : Derives Γ (successor scope b))
    (variableCode : Derives Γ (SyntaxVariableSyntax.code false w z term))
    (typed : Derives Γ (SyntaxTermSyntax.term w z scope term))
    (head : Derives Γ (singleCode 9 w child raw))
    (actual : Derives Γ (substituted w table nil a z z b raw Q))
    {a₀ T₀ S₀ : Fin m} {prior : Fin 10 → Fin m}
    (previous : Derives Γ (ForcingWeakenedImages.data w a₀ z z b scope T₀ S₀ prior))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (alpha : Fin l)
      (images : Fin 10 → Fin l) (outputs : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      images 2 = r (prior 2) → images 3 = r (prior 3) →
      Derives Δ (quantifiedData true (r w) (r z) (r a) (r z) alpha (r b) (r one) (r scope) (r term)
        (r table) (r nil) (r raw) (r child) (r Q) images outputs) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_input zf w z a b table nil raw child Q one scope term hw hz oneZ big variableCode typed head actual out ?_
  intro l Δ r alpha zf₁ lift input
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  refine ForcingWeakenedImages.with_tables zf₁
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (lift previous))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift lists)) (out.rename r) ?_
  intro k Ξ s v zf₂ move bound free data
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (lift h))
  have opening := ForcingFreshParentOpening.produce_quantified_at_images zf₂ true
    (e w) (e z) (e a) (e z) (s alpha) (e b) (e one) (e scope) (e term) (e table) (e nil)
    (e raw) (e child) (e Q) v
    (of_eq (ForcingFreshParentOpening.quantifiedInput_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move input)) data
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 9 (fun t u => quantifiedData true (t (e w)) (t (e z)) (t (e a)) (t (e z))
    (t (s alpha)) (t (e b)) (t (e one)) (t (e scope)) (t (e term)) (t (e table)) (t (e nil))
    (t (e raw)) (t (e child)) (t (e Q)) (t ∘ v) u) opening (out.rename e) ?_
  intro j Ω t u zf₃ up opened
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) (t (s alpha)) (t ∘ v) u zf₃
    (fun h => of_eq (rename_comp _ e t) (up (pass h))) (congrArg t bound) (congrArg t free) opened)

/-- Construct Collection's totality proof from the actual Separation
equation, at every internally coded witness formula and parameter length. -/
theorem from_equation {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b count first second D nil setTerm : Fin m} (d : DomainImplication Γ w z b count first second D nil setTerm)
    (matrix copy a T S equation Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (env : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (cEnv : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (sr : Derives Γ (.mem z a)) (cr : Derives Γ (.mem z d.next))
    (sf : Derives Γ (StructuralListFieldSyntax.field w T z setTerm)) (cf : Derives Γ (StructuralListFieldSyntax.field w d.table z setTerm))
    (graph : Derives Γ (HornExprSyntax.graph filteredEquation w (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (sep : Derives Γ (substituted w T S a z z b equation Q)) (positive : Derives Γ (implication test w z b G Q))
    (direct : ForcingCollectionAssignment.DirectQuery) (raw : Fin m) (gs : Fin 4 → Fin m)
    (baseLists : Derives Γ (ForcingCollectionColumns.domainLists w z b count setTerm D d.table T))
    (both : Derives Γ (ForcingCollectionAssignment.commonMatrix w count z raw first second gs))
    (chain : Derives Γ (SchemaIndexSyntax.chain count gs)) (sepBase : Derives Γ (.equal a (gs 1)))
    (head : Derives Γ (singleCode 10 w second matrix)) : Derives Γ (implication test w z b G d.totality) := by
  let out := implication test w z b G d.totality
  have coll := Derives.conjL (.conjR d.atChildren)
  have collHead := Derives.conjR (.conjR (.conjR (.conjR d.source)))
  refine ForcingFilterAssignment.with_equation_body zf w matrix copy equation hw env graph out ?_
  intro l Δ r child zf₁ lift origin sepHead
  refine ForcingExistentialTransfer.with_fresh_term zf₁ (r w) (r z) (r b)
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (lift (.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ typed)))) (out.rename r) ?_
  intro k Ξ s one scope term zf₂ up h1 big varCode termType
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (lift h))
  apply of_eq (rename_comp out r s).symm
  refine with_index zf₂ (e w) (e z) (e a) (e b) (e T) (e S) (e equation) (s child) (e Q) one scope term
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) h1 big varCode termType
    (of_eq (singleCode_rename _ _ _ _ s) (up sepHead))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass sep)) (out.rename e) ?_
  intro j Ω t alpha vi vo zf₃ move valid
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (move (pass h))
  apply of_eq (rename_comp out e t).symm
  refine with_shared_index zf₃ (u w) (u z) (u d.next) (u b) (u d.table) (u nil) (u d.left) (u d.inner)
    (u d.totality) (t one) (t scope) (t term) (of_eq (omega_rename _ u) (keep hw))
    (of_eq (empty_rename _ u) (keep hz)) (of_eq (successor_rename _ _ t) (move h1))
    (of_eq (successor_rename _ _ t) (move big)) (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ t) (move varCode))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (move termType))
    (of_eq (singleCode_rename _ _ _ _ u) (keep collHead))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (keep coll)) (.conjL (.conjR valid)) (out.rename u) ?_
  intro n Θ v beta ci co zf₄ push boundMap freeMap collected
  let μ := v ∘ u
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F u v) (push (keep h))
  apply of_eq (rename_comp out u v).symm
  refine eliminate_objects zf₄ 1 (fun x val => SyntaxWeakenFreeSyntax.weakened
    (x (μ w)) (x (μ z)) (x (μ b)) (x (v (t scope))) (x (μ G)) (val 0))
    (SyntaxWeakenFreeOutput.exists_output zf₄ (μ w) (μ z) (μ b) (v (t scope)) (μ G)
      (of_eq (omega_rename _ μ) (send hw)) (.conjI (of_eq (formulaCode_rename _ _ _ _ μ) (send typed))
        (of_eq (successor_rename _ _ (v ∘ t)) (of_eq (rename_comp _ t v) (push (move big)))))) (out.rename μ) ?_
  intro p Λ x W zf₅ last weak
  let ρ := x ∘ μ
  let kx := x ∘ v ∘ t
  have carry {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F μ x) (last (send h))
  have sepAt := of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x ∘ v))
    (of_eq (rename_comp _ v x) (last (push valid)))
  have collAt := of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x) (last collected)
  have atIndex := ForcingOldParentInstance.from_opened zf₅ test _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ρ G) (W 0)
    ((x ∘ v) ∘ vi) ((x ∘ v) ∘ vo) sepAt weak (of_eq (implication_rename _ _ _ _ _ _ ρ) (carry positive))
  have rawChild := of_eq (HornExprSyntax.graph_rename _ _ _ _ (kx ∘ s))
    (of_eq (rename_comp _ (t ∘ s) (x ∘ v))
      (of_eq (rename_comp _ v x) (last (push (of_eq (rename_comp _ s t) (move (up origin)))))))
  have common := ForcingCollectionPrefix.from_openings zf₅ sepAt collAt (congrArg x boundMap) (congrArg x freeMap)
    (carry sr) (carry cr) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (carry sf))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (carry cf))
  have target := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ collAt
  have hω := of_eq (omega_rename _ ρ) (carry hw)
  have h0 := of_eq (empty_rename _ ρ) (carry hz)
  have scopes := of_eq (SchemaIndexSyntax.chain_rename _ _ ρ) (carry chain)
  have colBase := OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic zf₅).base.extensionality
    (of_eq (successor_rename _ _ ρ) (carry d.successor)) (.conjL scopes)
  have cs := InstantiateBinderGeometry.successor_point zf₅ _ _ _ _ colBase (.conjL (.conjR scopes))
    (.conjL (.conjR (.conjR (.conjL collAt))))
  have vs := InstantiateBinderGeometry.successor_point zf₅ _ _ _ _ (carry sepBase) (.conjL (.conjR (.conjR scopes)))
    (.conjL (.conjR (.conjR (.conjL sepAt))))
  have atWitness : ForcingCollectionPoint.AtWitness Λ (ρ w) (ρ z) (kx scope) (x (v alpha)) (x (v (vo 7)))
      (x (v (vi 9))) (x beta) (x (co 7)) (x (ci 9)) (ρ first) (ρ second) := by
    refine ForcingCollectionColumns.from_tables direct _ _ _ _ _ _ _ _ _ _ _ _ _ (ρ ∘ gs) hω
      (of_eq (ForcingCollectionAssignment.commonMatrix_rename _ _ _ _ _ _ _ ρ) (carry both)) vs cs ?_
      (ForcingCollectionBinder.tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ hω h0)
    intro l₁ Δ₁ h cGraph vGraph zf₆ extend cRows vRows
    let η := h ∘ ρ
    have transfer {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P ρ h) (extend (carry pr))
    have cData := of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) (extend collAt)
    have vData := of_eq (quantifiedData_rename true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) (extend sepAt)
    have cOpened := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cData
    have vOpened := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vData
    exact ForcingCollectionColumns.at_index zf₆ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (η ∘ gs)
      (h ∘ x ∘ ci) (h ∘ (x ∘ v) ∘ vi) (of_eq (omega_rename _ η) (transfer hw))
      (of_eq (ForcingCollectionColumns.domainLists_rename _ _ _ _ _ _ _ _ η) (transfer baseLists))
      (.conjL (.conjR cData)) (.conjL (.conjR vData)) (extend colBase) (transfer sepBase)
      (congrArg (h ∘ x) boundMap) (congrArg (h ∘ x) freeMap)
      (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL cData))))))))
      cOpened.prefixed vOpened.prefixed cRows vRows
  have matched : ForcingCollectionPoint.MatchAt Λ (ρ ∘ ForcingSchemaSeparation.ParentInputs matrix copy)
      (ρ ∘ ForcingSchemaSeparation.ParentInputs first second) (ρ w) (ρ z) (kx scope) (x (v alpha)) (x (v (vo 7)))
      (x (v (vi 9))) (kx (s child)) (x (v (vo 8))) (x beta) (x (co 7)) (x (ci 9)) (ρ d.inner) (x (co 8)) :=
    ForcingCollectionPoint.match_witness (ρ w) (ρ z) (kx scope) (x (v alpha)) (x (v (vo 7)))
    (x (v (vi 9))) (kx (s child)) (x (v (vo 8))) (x beta) (x (co 7)) (x (ci 9)) (ρ d.inner) (x (co 8))
    (ρ ∘ ForcingSchemaSeparation.ParentInputs matrix copy) (ρ ∘ ForcingSchemaSeparation.ParentInputs first second)
    hω h0 (of_eq (singleCode_rename _ _ _ _ ρ) (carry head)) atWitness
  have lookup := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sepAt
  have consequence := ForcingCollectionPoint.at_equation zf₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (kx one) (kx term) hω h0
    (of_eq (HornExprSyntax.environmentNat_rename _ _ _ ρ) (carry env)) (of_eq (HornExprSyntax.environmentNat_rename _ _ _ ρ) (carry cEnv))
    (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak) rawChild
    (of_eq (HornExprSyntax.graph_rename _ _ _ _ ρ) (carry (.conjL (.conjR (.conjR d.source)))))
    lookup.query target.query atIndex (.conjL (.conjR (.conjR (.conjR (.conjL collAt))))) common matched
  have hOne := Derives.conjL (.conjR (.conjR (.conjR (.conjL collAt))))
  have absG := ForcingFreshBackground.derive zf₅ (ρ w) (ρ z) (ρ b) (kx one) (kx scope) (ρ G) (W 0)
    (.conjI hω (.conjI h0 (.conjI hOne weak)))
  exact of_eq (rename_comp out μ x).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm
    (ForcingUniversalTransfer.close_at_query zf₅ _ _ _ _ _ _ _ _ _ _ hω h0
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry typed)) absG target.abstracted target.binderCode consequence))

end PPAC.Migration.ForcingCollectionTotality
