import PPAC.Migration.ForcingCollectionSeeds
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingCollectionTotality
import PPAC.Migration.ForcingCollectionFamilyBound
import PPAC.Migration.ForcingCollectionEntry
import PPAC.Migration.ForcingCollectionFamilyCompiler
import PPAC.Migration.ForcingCollectionSites
import PPAC.Migration.ForcingScopeIdentity
import PPAC.Migration.ForcingTargetTheory

namespace PPAC.Migration.ForcingCollectionGround
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open ForcingFilterAssignment
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem with_closed_scope_substitution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a n : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (.mem a w)) (hn : Derives Γ (formulaCode w n z z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (M L index : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMapCodeSyntax.encoded (r w) index (r z) (r a) M) →
      Derives Δ (SyntaxFreeSubstSyntax.codeConversion (r w) (r z) (r a) L M) →
      Derives Δ (FreeSubstProgramSyntax.executed (r w) (r z) (r z) (r a) L (r n) (r n)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => ForcingScopeIdentity.diagonalCode (r w) (r z) (r a) (v 0))
    (ForcingScopeIdentity.empty_diagonal_exists hZ w z a hw hz ha) out ?_
  intro l Δ r M hZ1 lift hM
  have hCode := ForcingScopeIdentity.map_code (r w) (r z) (r a) (M 0) hM
  refine eliminate_objects hZ1 1 (fun s v =>
    SyntaxFreeSubstSyntax.codeConversion (s (r w)) (s (r z)) (s (r a)) (v 0) (s (M 0)))
    (SyntaxFreeSubstCode.from_map hZ1 (r w) (r z) (r a) (M 0) (of_eq (omega_rename _ r) (lift hw))
      hCode) (out.rename r) ?_
  intro l1 Δ1 s L hZ2 move hL
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift hF))
  have hMap := of_eq (ForcingScopeIdentity.diagonalCode_rename _ _ _ _ s) (move hM)
  have hRun := ForcingTargetTheory.closed_empty_substitution hZ2 (e w) (e z) (e a) (L 0) (e n) (s (M 0))
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
    hMap hL (of_eq (formulaCode_rename _ _ _ _ e) (carry hn))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t v =>
    (SyntaxMapCodeSyntax.encoded (t (e w)) (v 0) (t (e z)) (t (e a)) (t (s (M 0)))).conj
      (SyntaxRenameTermIdentity.diagonal (v 0))) hMap (out.rename e) ?_
  intro l2 Δ2 t index hZ3 next hIndex
  let ρ := t ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (rename_comp F e t) (next (carry hF))
  exact of_eq (rename_comp out e t).symm
    (use ρ (t (s (M 0))) (t (L 0)) (index 0) hZ3 carry2 (.conjL hIndex)
      (of_eq (SyntaxFreeSubstSyntax.codeConversion_rename _ _ _ _ _ t) (next hL))
      (of_eq (FreeSubstProgramSyntax.executed_rename _ _ _ _ _ _ _ t) (next hRun)))

structure CollectionInstance {m} (Γ : Context m) (w z b count raw full D nil : Fin m) (scopes : Fin 4 → Fin m) where
  first : Fin m
  second : Fin m
  core : Fin m
  query : Fin m
  firstRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 1 w count z raw first scopes)
  secondRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z raw second scopes)
  template : Derives Γ (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram true) w
    (ForcingSchemaSeparation.ParentInputs first second) core)
  closure : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure w core count full)
  atParameters : Derives Γ (substituted w D nil count z z b core query)
  proof : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b query)

theorem with_collection_instance {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b count raw full D nil : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (table : Derives Γ (termList w count z b D))
    (result : Derives Γ (SchemaAxiomCompilation.schemaResult true w count z raw full scopes))
    (parent : Derives Γ (substituted w nil nil z z z b full full))
    (root : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b full))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      CollectionInstance Δ (r w) (r z) (r b) (r count) (r raw) (r full) (r D) (r nil) (r ∘ scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 2 (fun r v =>
    (SchemaAxiomCompilation.compiledMatrix 1 (r w) (r count) (r z) (r raw) (v 0) (r ∘ scopes)).conj
    ((SchemaAxiomCompilation.compiledMatrix 2 (r w) (r count) (r z) (r raw) (v 1) (r ∘ scopes)).conj (SchemaAxiomAssembly.assembled true (r w) (r count)
      (ForcingSchemaSeparation.ParentInputs (v 0) (v 1)) (r full)))) result out ?_
  intro l Δ r x zf move pieces
  let args := ForcingSchemaSeparation.ParentInputs (x 0) (x 1)
  refine eliminate_objects zf 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    ((HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram true) (s (r w)) (s ∘ args) (v 0)).conj
      (SyntaxUnaryIterationSyntax.forallClosure (s (r w)) (v 0) (s (r count)) (s (r full)))))
    (.conjR (.conjR pieces)) (out.rename r) ?_
  intro k Ξ s c zf₁ up coreRow
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  let p : ParameterClosure.Frame k := ⟨e w, e z, e b, e count, e D, e nil, c 0⟩
  have finished := ParameterClosure.finish zf₁ p (e full) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (.conjL coreRow) (of_eq (termList_rename _ _ _ _ _ e) (pass table))
    (.conjR (.conjR coreRow)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass parent))
    (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ e) (pass root))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 1 (fun t v => (substituted (t p.w) (t p.D) (t p.nil) (t p.count)
    (t p.z) (t p.z) (t p.b) (t p.core) (v 0)).conj
    (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) (t p.w) (t p.z) (t p.b) (v 0)))
    finished (out.rename e) ?_
  intro j Θ t v zf₂ lift inst
  let μ := t ∘ e
  let st := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass pr))
  have before {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (up pr))
  apply of_eq (rename_comp out e t).symm
  refine use μ zf₂ keep ⟨st (x 0), st (x 1), t (c 0), v 0,
    of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ st) (before (.conjL pieces)),
    of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ st) (before (.conjL (.conjR pieces))), ?_,
    of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ t) (lift (.conjR (.conjR coreRow))),
    .conjL inst, .conjR inst⟩
  have graph := of_eq (HornExprSyntax.graph_rename _ _ _ _ t) (lift (.conjL (.conjR coreRow)))
  change Derives Θ (HornExprSyntax.graph _ (μ w) (st ∘ ForcingSchemaSeparation.ParentInputs (x 0) (x 1)) _) at graph
  rw [ForcingSchemaSeparation.parentInputs_map] at graph
  exact graph

/-- Read the actual checked ground axiom and replay its closed root in the
current free scope. The same empty substitution is available at that root. -/
theorem with_ground_proof {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (collection : Bool)
    (w z b count predicate nil : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hb : Derives Γ (.mem b w))
    (hc : Derives Γ (.mem count w)) (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (nilTyped : Derives Γ (termList w z z b nil))
    (checked : Derives Γ (SchemaBodyReification.schemaProof collection w z count predicate scopes))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw full : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) raw
        (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) (r ∘ scopes)) (r predicate)) →
      Derives Δ (SchemaAxiomCompilation.schemaResult collection (r w) (r count) (r z) raw full (r ∘ scopes)) →
      Derives Δ (substituted (r w) (r nil) (r nil) (r z) (r z) (r z) (r b) full full) →
      Derives Δ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) full) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 2 (fun r v => SchemaBodyReification.schemaProofData collection
    (r w) (r z) (r count) (r predicate) (v 0) (v 1) (r ∘ scopes)) checked out ?_
  intro l Δ r v zf move data
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hz₁ := of_eq (empty_rename _ r) (move hz)
  have result := Derives.conjL (.conjR data)
  have typed := SchemaShellTyping.result_type zf collection _ _ _ _ _ (r ∘ scopes) hw₁ (move hc) hz₁
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain)) result
  have atScope : Derives Δ ((InternalProofConjunction.proved (OriginalAxiomCodeTest.test false)
      (r w) (r z) (r b) (v 1)).conj
      (substituted (r w) (r nil) (r nil) (r z) (r z) (r z) (r b) (v 1) (v 1))) := by
    refine with_closed_scope_substitution zf (r w) (r z) (r b) (v 1) hw₁ hz₁ (move hb) typed _ ?_
    intro k Ξ s M L index zf₁ lift encoded conversion executed
    simp only [Formula.rename, InternalProofConjunction.proved_rename, substituted_rename]
    have hw₂ := of_eq (omega_rename _ s) (lift hw₁)
    have hz₂ := of_eq (empty_rename _ s) (lift hz₁)
    exact .conjI (NativeProofQuotation.closed_root_at_scope zf₁ _ _ _ L _ hw₂ hz₂ executed
      (of_eq (InternalAxiomProof.provable_rename _ _ _ s) (lift (.conjR (.conjR data)))))
      (ForcingFilterAssignment.closed_query_of_execution zf₁ _ _ _ _ _ _ hw₂ hz₂
        (of_eq (by simp only [termList_rename]) (lift (move nilTyped))) executed)
  exact use r (v 0) (v 1) zf move (.conjL data) result (.conjR atScope) (.conjL atScope)

structure Applied {m} (Γ : Context m) (w z b count valid witness D nil : Fin m) (gs : Fin 4 → Fin m) where
  validRaw : Fin m
  validAxiom : Fin m
  witnessRaw : Fin m
  witnessAxiom : Fin m
  validBody : Derives Γ (ProjectCompilerCodeSyntax.compiled w validRaw (gs 0) valid)
  witnessBody : Derives Γ (ProjectCompilerCodeSyntax.compiled w witnessRaw (gs 1) witness)
  filter : GroundInstance Γ w z b count validRaw validAxiom D nil gs
  collect : CollectionInstance Γ w z b count witnessRaw witnessAxiom D nil gs

/-- Instantiate both axiom roots using the very same object parameter tuple. -/
theorem with_applied {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b count valid witness D nil : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hb : Derives Γ (.mem b w))
    (hc : Derives Γ (.mem count w)) (chain : Derives Γ (SchemaIndexSyntax.chain count gs))
    (nilTyped : Derives Γ (termList w z z b nil)) (table : Derives Γ (termList w count z b D))
    (sep : Derives Γ (SchemaBodyReification.schemaProof false w z count valid gs))
    (col : Derives Γ (SchemaBodyReification.schemaProof true w z count witness gs))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Applied Δ (r w) (r z) (r b) (r count) (r valid) (r witness) (r D) (r nil) (r ∘ gs) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_ground_proof hZ false w z b count valid nil gs hw hz hb hc chain nilTyped sep out ?_
  intro l Δ r raw full zf move validBody result parent proof
  refine with_ground_instance zf _ _ _ _ raw full (r D) (r nil) (r ∘ gs)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (termList_rename _ _ _ _ _ r) (move table)) result parent proof (out.rename r) ?_
  intro k Ξ s zf₁ step filter
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (step (move h))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_ground_proof zf₁ true (e w) (e z) (e b) (e count) (e witness) (e nil) (e ∘ gs)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) (pass hb) (pass hc)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)) (of_eq (termList_rename _ _ _ _ _ e) (pass nilTyped))
    (of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ e) (pass col)) (out.rename e) ?_
  intro l₁ Δ₁ t raw₁ full₁ zf₂ next witnessBody result₁ parent₁ proof₁
  let u := t ∘ e
  have up {F : Formula m} (h : Derives Γ F) : Derives Δ₁ (F.rename u) :=
    of_eq (rename_comp F e t) (next (pass h))
  refine of_eq (rename_comp out e t).symm ?_
  refine with_collection_instance zf₂ _ _ _ _ raw₁ full₁ (u D) (u nil) (u ∘ gs)
    (of_eq (omega_rename _ u) (up hw)) (of_eq (empty_rename _ u) (up hz))
    (of_eq (termList_rename _ _ _ _ _ u) (up table)) result₁ parent₁ proof₁ (out.rename u) ?_
  intro l₂ Δ₂ v zf₃ lift collect
  let a := v ∘ u
  have take {F : Formula m} (h : Derives Γ F) : Derives Δ₂ (F.rename a) :=
    of_eq (rename_comp F u v) (lift (up h))
  have vb : Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) raw (r (gs 0)) (r valid)) := validBody
  have wb : Derives Δ₁ (ProjectCompilerCodeSyntax.compiled (u w) raw₁ (u (gs 1)) (u witness)) := witnessBody
  exact of_eq (rename_comp out u v).symm (use a zf₃ take ⟨v (t (s raw)), v (t (s full)), v raw₁, v full₁,
    of_eq (by simp only [ProjectCompilerCodeSyntax.compiled_rename]; rfl) (lift (next (step vb))),
    of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ v) (lift wb), (filter.map t next).map v lift, collect⟩)

/-- The source parameters and actual background (ending in the parent name)
are joined inside omega. Both schemas see exactly this concatenation. -/
theorem at_assignments {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {H : Formula (k+1)}
    {w z f j n matrix : Fin m} {scopes : Fin 4 → Fin m}
    (row : ForcingCollectionSeeds.GroundRow Γ H w z f j n matrix scopes)
    (b params background nil : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (.mem b w)) (nilTyped : Derives Γ (termList w z z b nil))
    (front : Derives Γ (termList w n z b params)) (base : Derives Γ (termList w f z b background))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListCodeSyntax.agree (r w) (r n) (r params) D) →
      Derives Δ (StructuralListProjectionSyntax.iteration false (r w) D (r n) (r background)) →
      Applied Δ (r w) (r z) (r b) (r row.count) (r row.schemas.valid) (r row.schemas.witness)
        D (r nil) (r ∘ row.gs) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_assignment hZ w z b f background n params hw base front out ?_
  intro l Δ r width D zf move joined
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have countEq := ZFArithmetic.add_unique zf _ (r f) (r n) width (r row.count) hw₁ (move (.conjL front))
    (.conjL joined) (ZFArithmetic.add_commute zf _ _ _ _ hw₁ (move (.conjL front)) (move (.conjL base))
      (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.parameters)))
  let F := termList (r w).castSucc (Fin.last l) (r z).castSucc (r b).castSucc D.castSucc
  have before : Derives Δ (F.instantiate width) := of_eq
    (by simp only [F, Formula.instantiate, termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.conjL (.conjR joined))
  have typed : Derives Δ (termList (r w) (r row.count) (r z) (r b) D) := by
    simpa only [F, Formula.instantiate, termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      using Derives.eqSubst F countEq before
  refine with_applied zf _ _ _ _ _ _ D (r nil) (r ∘ row.gs) hw₁
    (of_eq (empty_rename _ r) (move hz)) (move hb) (move row.countNat)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain))
    (of_eq (termList_rename _ _ _ _ _ r) (move nilTyped)) typed
    (of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ r) (move row.schemas.separation))
    (of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ r) (move row.schemas.collection)) (out.rename r) ?_
  intro q Ξ s zf₁ step applied
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) : Derives Ξ (J.rename e) :=
    of_eq (rename_comp J r s) (step (move h))
  exact of_eq (rename_comp out r s).symm (use e (s D) zf₁ pass
    (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ s) (step (.conjR (.conjR (.conjR joined)))))
    (of_eq (StructuralListProjectionSyntax.iteration_rename _ _ _ _ _ s) (step (.conjL (.conjR (.conjR joined))))) applied)

theorem CollectionInstance.at_domain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count raw full D nil : Fin m} {gs : Fin 4 → Fin m}
    (g : CollectionInstance Γ w z b count raw full D nil gs) (setTerm : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ht : Derives Γ (SyntaxTermSyntax.term w z b setTerm))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      DomainImplication Δ (r w) (r z) (r b) (r count) (r g.first) (r g.second)
        (r D) (r nil) (r setTerm) → Derives Δ (out.rename r)) : Derives Γ out := by
  have nat₁ := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 1 _ _ _ _ _ _ g.firstRow))
  have nat₂ := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 2 _ _ _ _ _ _ g.secondRow))
  have inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs g.first g.second)) :=
    .conjI nat₁ (.conjI nat₂ (.conjI nat₂ (.impI (.hyp (Or.inl rfl)))))
  refine with_set_query hZ ForcingCollectionAntecedent.body w z b count D nil g.first g.second
    g.core g.query setTerm hw hz ht inputs g.template g.atParameters g.proof out ?_
  intro l Δ r body target one query next table zf move atBody _ _ _ _ succ_ cons atQuery proof
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have inputs₁ := of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (move inputs)
  change Derives Δ (HornExprSyntax.environmentNat 3 (r w) (r ∘ ForcingSchemaSeparation.ParentInputs g.first g.second)) at inputs₁
  rw [ForcingSchemaSeparation.parentInputs_map] at inputs₁
  refine ForcingCollectionAntecedent.with_edges zf (r w) (r g.first) (r g.second) body hw₁ inputs₁ atBody
    (out.rename r) ?_
  intro l₁ Γ₁ s A B U zf₁ step left right inner binary unary
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (step (move h))
  have edge : Derives Γ₁ (ForcingCollectionAntecedent.children (e w) (e g.first) (e g.second)
      (s body) A B U) := .conjI left (.conjI right (.conjI inner (.conjI binary unary)))
  have sub := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step atQuery)
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 2 (fun t v => ForcingFormulaDiagram.binaryData 2 (t (e w))
    (t (s table)) (t (e nil)) (t (s next)) (t (e z)) (t (e z)) (t (e b))
    (t A) (t B) (t (s query)) (v 0) (v 1))
    (ForcingFormulaDiagram.binary_output zf₁ 2 _ _ _ _ _ _ _ _ _ _ _
      (of_eq (omega_rename _ e) (pass hw)) binary sub) (out.rename e) ?_
  intro l₂ Γ₂ t v zf₂ lift pair
  let u := t ∘ e
  have up {F : Formula m} (h : Derives Γ F) : Derives Γ₂ (F.rename u) :=
    of_eq (rename_comp F e t) (lift (pass h))
  exact of_eq (rename_comp out e t).symm (use u zf₂ up
    ⟨t (s next), t (s table), t (s body), t A, t B, t U, t (s query), v 0, v 1,
      of_eq (by simp only [successor_rename]; rfl) (lift (step succ_)),
      of_eq (by simp only [StructuralListSyntax.consCode_rename]; rfl) (lift (step cons)),
      of_eq (ForcingCollectionAntecedent.children_rename _ _ _ _ _ _ _ t) (lift edge),
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift sub), pair,
      of_eq (by simp only [InternalProofConjunction.proved_rename]; rfl) (lift (step proof))⟩)

/-- The collection product uses the entries of sigma itself and the original
condition carrier. In the parent-name query these are slots 40 and 33. -/
def indexProductBody : Formula 42 :=
  (ForcingCohenCoordinates.cartesian (Fin.last 40).castSucc (33 : Fin 41).castSucc (Fin.last 41)).conj
    ForcingCollectionEntry.denseIndexAtProduct

attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct

private theorem index_product_realize (N : YesMetaZFC.Logic.FirstOrder.Structure.{0,0,0,0}
    YesMetaZFC.SetTheory.PureSetLanguage) (hN : YesMetaZFC.Logic.FirstOrder.Theory.Models N nativeZF)
    (v : Fin 41 → N.Carrier .set) (parent : Formula.Realize
      (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct N).mem v ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct N).mem v (.ex indexProductBody) := by
  obtain ⟨product, hProduct⟩ := ForcingCohenCoordinates.exists_cartesian hN (v (Fin.last 40)) (v 33)
  have same : Fin.lastCases (v (Fin.last 40)) (fun i : Fin 40 => v i.castSucc) = v := by
    funext i
    induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  refine ⟨product, ?_, ForcingCollectionEntry.dense_at_product ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain N hN v product hProduct (ForcingTargetTheory.constructible_name_preorder hN v parent)
    (fun child c entry => ForcingSeparationConstructible.name_of_entry hN (fun i : Fin 40 => v i.castSucc)
      (v (Fin.last 40)) child (same.symm ▸ parent) ⟨c, entry⟩)⟩
  apply (ForcingCohenCoordinates.cartesian_semantics (M := N) (Fin.lastCases product v)
    (Fin.last 40).castSucc (33 : Fin 41).castSucc (Fin.last 41)).mpr
  simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hProduct

/-- In the background of the actual bounding name, each condition in P
    is below itself. The name stays at free slot 40 and q is freshly bound. -/
private def boundNameDiagonalFor (R : Formula 42) : Formula 41 :=
  .all ((Formula.mem (Fin.last 41) (33 : Fin 41).castSucc).imp
    (ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc) (Fin.last 41) (Fin.last 41)))

def boundNameDiagonal := boundNameDiagonalFor ForcingTargetTheory.constructibleOrder

private theorem diagonal_from_preorder (R : Formula 42) (N : YesMetaZFC.Logic.FirstOrder.Structure.{0,0,0,0}
    YesMetaZFC.SetTheory.PureSetLanguage) (v : Fin 41 → N.Carrier .set)
    (pre : ForcingAtomicBasic.PreorderOn (M := N) R (fun i : Fin 40 => v i.castSucc) (v (33 : Fin 40).castSucc)) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct N).mem v (boundNameDiagonalFor R) := by
  change ∀ q, _ → _
  intro q hq
  apply (ForcingMapConditions.rel_semantics (M := N) (Fin.lastCases q v)
    R (fun i : Fin 40 => i.castSucc.castSucc)
    (Fin.last 41) (Fin.last 41)).mpr
  simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using
    pre.1 q hq

theorem bound_name_diagonal_native : YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
    (ForcingExistDomainSource.source (ForcingTargetTheory.constructibleNameDomain.imp boundNameDiagonal)) :=
  ForcingCollectionFamilyBound.source_implication _ _ (fun N hN v domI =>
    diagonal_from_preorder _ N v (ForcingTargetTheory.constructible_name_preorder hN v domI))

private def boundPreorderSlots : Fin 42 → Fin 41 :=
  Fin.lastCases (Fin.last 40) (Fin.lastCases 33 (fun i : Fin 40 => i.castSucc))

private def boundNamePreorderFor (R : Formula 42) : Formula 41 :=
  (ForcingPreorderCode.source R).rename boundPreorderSlots

/-- The full fixed preorder at the background of the bounding name. -/
def boundNamePreorder := boundNamePreorderFor ForcingTargetTheory.constructibleOrder

private theorem bound_preorder_realize (R : Formula 42)
    (N : YesMetaZFC.Logic.FirstOrder.Structure.{0,0,0,0} YesMetaZFC.SetTheory.PureSetLanguage)
    (v : Fin 41 → N.Carrier .set)
    (pre : ForcingAtomicBasic.PreorderOn (M := N) R (fun i : Fin 40 => v i.castSucc) (v (33 : Fin 40).castSucc)) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct N).mem v
      (boundNamePreorderFor R) := by
  rw [boundNamePreorderFor, DefinableMinimaChoice.realize_rename, ForcingPreorderCode.source]
  apply (ForcingAtomicBasic.preorder_semantics (M := N) (fun i => v (boundPreorderSlots i)) R
    (fun i : Fin 40 => i.castSucc.castSucc) (Fin.last 40).castSucc).mpr
  simpa only [boundPreorderSlots, Fin.lastCases_castSucc, Fin.lastCases_last, show (33 : Fin 40).castSucc = (33 : Fin 41) by decide] using pre

theorem bound_name_preorder_native : YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
    (ForcingExistDomainSource.source (ForcingTargetTheory.constructibleNameDomain.imp boundNamePreorder)) :=
  ForcingCollectionFamilyBound.source_implication _ _ (fun N hN v domI =>
    bound_preorder_realize _ N v (ForcingTargetTheory.constructible_name_preorder hN v domI))

theorem index_product_native : YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
    (ForcingExistDomainSource.source (ForcingTargetTheory.constructibleNameDomain.imp (.ex indexProductBody))) :=
  ForcingCollectionFamilyBound.source_implication ForcingTargetTheory.constructibleNameDomain (.ex indexProductBody)
    (fun N hN v => index_product_realize N hN v)

open InternalProofBackground (implication implication_rename)

/-- Open sigma × P and then the valid-index subset of that same set. The
consumer receives the fresh valid set and its actual membership equation. -/
theorem Applied.refute_at_valid_indices {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count valid witness D nil : Fin m} {gs : Fin 4 → Fin m}
    (g : Applied Γ w z b count valid witness D nil gs) (j args G Q bare Bot : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil args z j z b bare Q))
    (parent : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw prod : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ p : ProductApplication Δ (r w) (r z) (r j) (r b) (r nil) (r args) raw prod (r G)
        (r count) (r g.validRaw) (r g.validAxiom) (r D) (r nil) (r ∘ gs) (quotedMatrix indexProductBody),
      p.AtFilteredName (r Bot)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Bot
  refine ForcingSeparationConstructible.with_name_consequence_at_query hZ (.ex indexProductBody)
    index_product_native w z j b nil args G bare Q hw hz hj hG hBare query parent out ?_
  intro l Δ r raw prod zf move quoted sub root
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm ?_
  refine (g.filter.map r move).refute_at_product indexProductBody zf (r j) (r nil) (r args)
    raw prod (r G) (r Bot) (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    quoted sub (of_eq (formulaCode_rename _ _ _ _ r) (move hG))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom)) root ?_
  intro k Ξ s zf₁ lift product
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (lift (move h))
  exact product.refute_at_filtered_name zf₁ (e Bot) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass bottom))
    (use e (s raw) (s prod) zf₁ pass product)

def CollectionInstance.map {m l} {Γ : Context m} {Δ : Context l} {w z b count raw full D nil : Fin m}
    {gs : Fin 4 → Fin m} (g : CollectionInstance Γ w z b count raw full D nil gs) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CollectionInstance Δ (r w) (r z) (r b) (r count) (r raw) (r full) (r D) (r nil) (r ∘ gs) where
  first := r g.first
  second := r g.second
  core := r g.core
  query := r g.query
  firstRow := of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ r) (move g.firstRow)
  secondRow := of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ r) (move g.secondRow)
  template := of_eq (by rw [HornExprSyntax.graph_rename, ← ForcingSchemaSeparation.parentInputs_map g.first g.second r]; rfl)
    (move g.template)
  closure := of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ r) (move g.closure)
  atParameters := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move g.atParameters)
  proof := of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ r) (move g.proof)

theorem CollectionInstance.with_raised {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count raw full D nil B : Fin m} {gs : Fin 4 → Fin m} {v : Fin 10 → Fin m}
    (g : CollectionInstance Γ w z b count raw full D nil gs) (hz : Derives Γ (empty z))
    (data : Derives Γ (ForcingWeakenedImages.data w count z z b B D nil v))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      CollectionInstance Δ (r w) (r z) (r B) (r count) (r raw) (r full) (r (v 8)) (r (v 9)) (r ∘ gs) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingSeparationConstructible.with_raised_mixed_query hZ w z count z b B D nil g.core g.query
    v data g.atParameters out ?_
  intro l Δ r U zf move atU weakening
  have raised := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move data)
  have ops := Derives.conjL (.conjR raised)
  let current := g.map r move
  have proof := ForcingOldParentInstance.raise_proof zf (OriginalAxiomCodeTest.test false)
    (r w) (r z) (r b) (r B) (r g.query) U (r (v 0)) (r (v 1)) (.conjL (.conjL raised))
    (of_eq (empty_rename _ r) (move hz)) (.conjL ops) (.conjL (.conjR ops)) weakening current.proof
  exact use r zf move ⟨current.first, current.second, current.core, U, current.firstRow,
    current.secondRow, current.template, current.closure, atU, proof⟩

/-- The first fresh slot is the product, the next one its separated subset.
Raise the checked Collection proof along both actual openings and instantiate
its domain at that second, freshly introduced, term. -/
theorem CollectionInstance.at_valid_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count raw full D nil B C term a f T S : Fin m} {gs : Fin 4 → Fin m}
    {v u : Fin 10 → Fin m} (g : CollectionInstance Γ w z b count raw full D nil gs)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (product : Derives Γ (ForcingWeakenedImages.data w count z z b B D nil v))
    (valid : Derives Γ (ForcingWeakenedImages.data w a f z B C T S u))
    (ht : Derives Γ (SyntaxTermSyntax.term w z C term)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (next : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      next 2 = r (u 2) → next 3 = r (u 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r count) (r z) (r z) (r B) (r C)
        (r (v 8)) (r (v 9)) next) →
      ∀ (first second : Fin l),
      Derives Δ (SchemaAxiomCompilation.compiledMatrix 1 (r w) (r count) (r z) (r raw) first (r ∘ gs)) →
      Derives Δ (SchemaAxiomCompilation.compiledMatrix 2 (r w) (r count) (r z) (r raw) second (r ∘ gs)) →
      DomainImplication Δ (r w) (r z) (r C) (r count) first second (next 8) (next 9) (r term) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine g.with_raised hZ hz product out ?_
  intro l Δ r zf move g₁
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ g₁.atParameters)
  refine ForcingWeakenedImages.with_tables zf
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move valid)) tables (out.rename r) ?_
  intro k Ξ s next zf₁ step left right data
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (step (move h))
  refine of_eq (rename_comp out r s).symm ?_
  refine (g₁.map s step).with_raised zf₁ (of_eq (empty_rename _ e) (pass hz)) data (out.rename e) ?_
  intro l₁ Δ₁ t zf₂ lift g₂
  let d := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) : Derives Δ₁ (F.rename d) :=
    of_eq (rename_comp F e t) (lift (pass h))
  refine of_eq (rename_comp out e t).symm ?_
  refine g₂.at_domain zf₂ (d term) (of_eq (omega_rename _ d) (keep hw)) (of_eq (empty_rename _ d) (keep hz))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ d) (keep ht)) (out.rename d) ?_
  intro l₂ Δ₂ x zf₃ up atDomain
  let y := x ∘ d
  let st := x ∘ t
  have done {F : Formula m} (h : Derives Γ F) : Derives Δ₂ (F.rename y) :=
    of_eq (rename_comp F d x) (up (keep h))
  exact of_eq (rename_comp out d x).symm (use y (st ∘ next) zf₃ done
    (congrArg st left) (congrArg st right)
    (of_eq (by simp only [ForcingWeakenedImages.data_rename]; rfl) (up (lift data)))
    (x g₂.first) (x g₂.second)
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ x) (up g₂.firstRow))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ x) (up g₂.secondRow)) atDomain)

private def boundQueryData {m} (w z j b nil args G : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingCollectionFamilyBound.nameFamilyBound) w (v 0)).conj
    ((substituted w nil args z j z b (v 0) (v 1)).conj
      (implication (OriginalAxiomCodeTest.test false) w z b G (v 1)))

private theorem boundQueryData_rename {m l} (w z j b nil args G : Fin m) (v : Fin 2 → Fin m)
    (r : Fin m → Fin l) :
    (boundQueryData w z j b nil args G v).rename r =
      boundQueryData (r w) (r z) (r j) (r b) (r nil) (r args) (r G) (r ∘ v) := by
  simp only [boundQueryData, Formula.rename, PureQuotationSyntax.formula_rename, substituted_rename, implication_rename,
    Function.comp_apply]

/-- The bound theorem is queried on the actual parent's name table, before
the product, valid set and family introduce their three fresh slots. -/
def boundAtName {m} (w z j b nil args G : Fin m) : Formula m :=
  existsMany 2 (boundQueryData (old 2 w) (old 2 z) (old 2 j) (old 2 b)
    (old 2 nil) (old 2 args) (old 2 G) (slot 2))

theorem boundAtName_rename {m l} (w z j b nil args G : Fin m) (r : Fin m → Fin l) :
    (boundAtName w z j b nil args G).rename r = boundAtName (r w) (r z) (r j) (r b) (r nil) (r args) (r G) := by
  have slots : lift 2 r ∘ slot 2 = slot 2 := funext (lift_slot 2 r)
  simp only [boundAtName, existsMany_rename, boundQueryData_rename, lift_old, slots]

private theorem bound_at_parent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z j b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (typed : Derives Γ (formulaCode w G z b))
    (quoted : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (atQ : Derives Γ (substituted w nil args z j z b bare Q))
    (parent : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (boundAtName w z j b nil args G) := by
  refine ForcingSeparationConstructible.with_name_consequence_at_query zf ForcingCollectionFamilyBound.nameFamilyBound
    ForcingCollectionFamilyBound.name_family_bound_native
    w z j b nil args G bare Q hw hz hj typed quoted atQ parent _ ?_
  intro l Δ r raw result zf₁ move quote query proof
  let v := SyntaxAtomSyntax.two raw result
  rw [boundAtName_rename]
  apply HornBinderRules.intro_many 2 _ v
  have slots : assign 2 v ∘ slot 2 = v := funext (assign_slot 2 v)
  rw [boundQueryData_rename]
  simp only [assign_old, slots]
  exact .conjI quote (.conjI query proof)

theorem bound_at_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B nil args G body : Fin m} {images : Fin 10 → Fin m}
    (bound : Derives Γ (boundAtName w z j b nil args G)) (hz : Derives Γ (empty z))
    (rows : Derives Γ (ForcingWeakenedImages.data w z j z b B nil args images))
    (g : OpenGuard Γ w z b B G body) (bodyType : Derives Γ (formulaCode w body z B)) :
    Derives Γ (boundAtName w z j B (images 8) (images 9) g.localGuard) := by
  let out := boundAtName w z j B (images 8) (images 9) g.localGuard
  let test := OriginalAxiomCodeTest.test false
  have hω := Derives.conjL (.conjL rows)
  have extraType := SyntaxWeakenFreeOutput.target_type w z b B G g.extra g.weakened
  have left := ForcingRelationGuardProof.project zf test false w z B g.extra body g.localGuard
    hω hz extraType bodyType g.typed g.joined
  refine eliminate_objects zf 2 (fun r v => boundQueryData (r w) (r z) (r j) (r b) (r nil) (r args)
    (r G) v) bound out ?_
  intro l Δ r v zf₁ move record
  have images₁ := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move rows)
  refine ForcingSeparationConstructible.with_raised_query_root zf₁ _ _ _ _ _ _ _ _ _ _ _ _ (r ∘ images)
    (of_eq (empty_rename _ r) (move hz)) images₁
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move g.weakened))
    (.conjL (.conjR record)) (.conjR (.conjR record)) (out.rename r) ?_
  intro k Ξ s result zf₂ up actual positive
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have checked := ForcingRelationGuardProof.chain zf₂ test (e w) (e z) (e B) (e g.localGuard) (e g.extra) result
    (of_eq (omega_rename _ e) (pass hω)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass g.typed)) (of_eq (formulaCode_rename _ _ _ _ e) (pass extraType))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ actual)
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass left)) positive
  apply of_eq (rename_comp out r s).symm
  rw [show out = boundAtName w z j B (images 8) (images 9) g.localGuard from rfl, boundAtName_rename]
  let pair := SyntaxAtomSyntax.two (s (v 0)) result
  apply HornBinderRules.intro_many 2 _ pair
  have slots : assign 2 pair ∘ slot 2 = pair := funext (assign_slot 2 pair)
  rw [boundQueryData_rename]
  simp only [assign_old, slots]
  exact .conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up (.conjL record))) (.conjI actual checked)

def mapGuard {m l} {Γ : Context m} {Δ : Context l} {w z b B G body : Fin m}
    (g : OpenGuard Γ w z b B G body) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OpenGuard Δ (r w) (r z) (r b) (r B) (r G) (r body) :=
  ⟨r g.extra, r g.localGuard,
    of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move g.weakened),
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move g.joined),
    of_eq (formulaCode_rename _ _ _ _ r) (move g.typed),
    of_eq (implication_rename _ _ _ _ _ _ r) (move g.propertyProof)⟩

/-- The name query may have a different source table from the opened axiom.
Use the very same two shift maps on its own tables. -/
theorem with_bound_after_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B nil args G body a f T S : Fin m} {images : Fin 10 → Fin m}
    (bound : Derives Γ (boundAtName w z j b nil args G)) (hz : Derives Γ (empty z))
    (rows : Derives Γ (ForcingWeakenedImages.data w a f z b B T S images))
    (g : OpenGuard Γ w z b B G body) (bodyType : Derives Γ (formulaCode w body z B))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (cols : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      cols 2 = r (images 2) → cols 3 = r (images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r z) (r j) (r z) (r b) (r B) (r nil) (r args) cols) →
      Derives Δ (boundAtName (r w) (r z) (r j) (r B) (cols 8) (cols 9) (r g.localGuard)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z j z b nil args) := by
    refine eliminate_objects zf 2 (fun r v => boundQueryData (r w) (r z) (r j) (r b) (r nil) (r args)
      (r G) v) bound _ ?_
    intro l Δ r v _ _ record
    exact of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r).symm
      (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ (.conjL (.conjR record))))
  refine ForcingWeakenedImages.with_tables zf rows tables out ?_
  intro l Δ r cols zf₁ move left right shifted
  let guard := mapGuard g r move
  exact use r cols zf₁ move left right shifted
    (bound_at_opening zf₁ (of_eq (boundAtName_rename _ _ _ _ _ _ _ r) (move bound))
      (of_eq (empty_rename _ r) (move hz)) shifted guard (of_eq (formulaCode_rename _ _ _ _ r) (move bodyType)))

open ForcingCollectionFamilyOpening (with_instance_table)

/-- Specialize a quoted universal at an actual term while retaining its direct mixed table. -/
private theorem with_quoted_instance {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {bs fs : PureSyntaxQuotation.Ctx} (template : PureSyntaxQuotation.Fm (YesMetaZFC.SetTheory.SetSort.set :: bs) fs)
    {w z a j b nil args G Y raw Q : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (term : Derives Γ (SyntaxTermSyntax.term w z b Y))
    (quoted : Derives Γ (PureQuotationSyntax.formula (.forallE .set template) w raw))
    (query : Derives Γ (substituted w nil args a j z b raw Q))
    (proof : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child one table result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula template (r w) child) →
      Derives Δ (successor one (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r Y) (r nil) table) →
      Derives Δ (substituted (r w) table (r args) one (r j) (r z) (r b) child result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree template) w hw out ?_
  intro l Δ r x zf₁ move quotes
  have q : Derives Δ (PureQuotationSyntax.formula template (r w) (x 0)) := quotes 0
  have hω := of_eq (omega_rename _ r) (move hw)
  have head : Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) (x 0) (r raw)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf₁ 9 [PureSyntaxQuotation.formulaTree template]
      (r w) (r raw) (fun _ => x 0) hω (.conjI q (.eqRefl _))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quoted))
  have actual := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  refine eliminate_objects zf₁ 1 (fun s y =>
    (SyntaxLogicalSyntax.singleCode 9 (s (r w)) (y 0) (s (r Q))).conj
      (SyntaxMixedFormulaRecursiveSyntax.check true (s (r w)) (s (x 0)) (s (r nil)) (s (r args))
        (s (r a)) (s (r j)) (s (r z)) (s (r b)) (y 0)))
    (ForcingMixedUnary.single_output zf₁ 9 true (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ _ _ _ _ _ _ hω head actual)
    (out.rename r) ?_
  intro k Ξ s y zf₂ up recBody
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have hω₂ := of_eq (omega_rename _ e) (pass hw)
  have h0 := of_eq (empty_rename _ e) (pass hz)
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)
  have ht := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass term)
  have root := ForcingDensityInstantiation.guarded_at_body zf₂ (e w) (e z) (e b) (y 0) (e Q) (e Y) (e G)
    hω₂ h0 (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atQ) (.conjL recBody) ht
    (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass proof))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_instance_table zf₂ hω₂ h0 ht (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (up head))
    (.conjL recBody) atQ root (out.rename e) ?_
  intro n Θ t alpha table result zf₃ step succ_ cell sub positive
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  exact of_eq (rename_comp out e t).symm (use u (t (s (x 0))) alpha table result zf₃ keep
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (step (up q))))
    succ_ cell sub positive)

private theorem all_matrix_quote (H : Formula 42) {m} {Γ : Context m} {w raw : Fin m}
    (h : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (.all H)) w raw)) :
    Derives Γ (PureQuotationSyntax.formula (.forallE .set (quotedMatrix H)) w raw) := h

/-- Instantiate the checked universal bound at the supplied family term. Keep
the substituted binder body so its existential can be opened by the consumer. -/
theorem with_bound_at_term {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nil args G Y : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (family : Derives Γ (SyntaxTermSyntax.term w z b Y))
    (bound : Derives Γ (boundAtName w z j b nil args G)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child one table result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (quotedMatrix ForcingCollectionFamilyBound.nameFamilyBody) (r w) child) →
      Derives Δ (successor one (r z)) → Derives Δ (StructuralListSyntax.consCode (r w) (r Y) (r nil) table) →
      Derives Δ (StructuralListFieldSyntax.field (r w) table (r z) (r Y)) →
      Derives Δ (substituted (r w) table (r args) one (r j) (r z) (r b) child result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 2 (fun r v => boundQueryData (r w) (r z) (r j) (r b) (r nil) (r args) (r G) v)
    bound out ?_
  intro l Δ r v zf₁ move record
  refine with_quoted_instance zf₁ (quotedMatrix ForcingCollectionFamilyBound.nameFamilyBody)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move family))
    (all_matrix_quote ForcingCollectionFamilyBound.nameFamilyBody (.conjL record))
    (.conjL (.conjR record)) (.conjR (.conjR record)) (out.rename r) ?_
  intro k Ξ s child one table result zf₂ lift q succ_ cell sub positive
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (lift (move h))
  have base := Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ (.conjL (.conjR record))))
  have field := StructuralListFieldCons.zero_value zf₂ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw))
    (pass (SyntaxTerms.range zf _ _ _ _ hw family)) (lift (.conjL (.conjL (.conjR (.conjR base))))) cell
    (of_eq (empty_rename _ e) (pass hz))
  exact of_eq (rename_comp out r s).symm (use e child one table result zf₂ pass q succ_ cell field sub positive)

open YesMetaZFC.SetTheory (SetSort)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context)

private def openedBoundMatrix (body : Formula 42) : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match quotedMatrix body with
  | .existsE .set body => body
  | _ => .falsum

def orbitMatrix := openedBoundMatrix ForcingCollectionFamilyBound.nameFamilyBody

/-- The fresh term is the actual bound name introduced by the existential
proved at Y. The extended table reads I, then Y, then the original name slots. -/
structure QuotedWitness {bs fs : PureSyntaxQuotation.Ctx} (form : PureSyntaxQuotation.Fm (.set :: bs) fs)
    {m} (Γ : Context m) (w z j b a table args raw result G : Fin m) where
  matrix : Fin m
  next : Fin m
  one : Fin m
  scope : Fin m
  term : Fin m
  images : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  quote : Derives Γ (PureQuotationSyntax.formula form w matrix)
  nextAt : Derives Γ (successor next a)
  opened : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a j next b one scope term
    table args raw matrix result images outputs)
  guard : OpenGuard Γ w z b scope G (outputs 8)

abbrev OrbitName {m} (Γ : Context m) (w z j b a table args raw result G : Fin m) :=
  QuotedWitness orbitMatrix Γ w z j b a table args raw result G

private def boundSide (body : Formula 42) (right : Bool) : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match openedBoundMatrix body with
  | .conj name edges => if right then edges else name
  | _ => .falsum

def orbitSide := boundSide ForcingCollectionFamilyBound.nameFamilyBody

private theorem orbit_name_domain_quote (H : Formula 41) :
    Syntax.formula (Syntax.lift (Syntax.lift (bound := []) (fun i : Fin 41 =>
        .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i))))
      (H.rename (Fin.lastCases (Fin.last 42) (fun i : Fin 40 => i.castSucc.castSucc.castSucc))) =
      ForcingAtomicMonoImages.boundDomainQuote H (0 : Fin 2) (fun i => i.castSucc) := by
  rw [Syntax.rename, ForcingAtomicMonoImages.boundDomainQuote]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Syntax.lift] <;> rfl

private theorem bound_name_domain_at_zero (R : Formula 42) (D H : Formula 41) :
    boundSide (ForcingCollectionFamilyBound.nameFamilyBodyWithDomains R D H) false =
      ForcingAtomicMonoImages.boundDomainQuote D (0 : Fin 2) (fun i => i.castSucc) :=
  orbit_name_domain_quote D

theorem orbit_name_domain_at_zero :
    orbitSide false =
      ForcingAtomicMonoImages.boundDomainQuote ForcingTargetTheory.constructibleNameDomain
        (0 : Fin 2) (fun i => i.castSucc) :=
  bound_name_domain_at_zero _ _ _

structure OrbitProperties {m} (Γ : Context m) (w z j b a table args result G : Fin m) where
  nameRaw : Fin m
  edgesRaw : Fin m
  name : Fin m
  edges : Fin m
  nameQuote : Derives Γ (PureQuotationSyntax.formula (orbitSide false) w nameRaw)
  edgesQuote : Derives Γ (PureQuotationSyntax.formula (orbitSide true) w edgesRaw)
  parts : Derives Γ (ForcingFormulaDiagram.binaryData 0 w table args a j z b nameRaw edgesRaw result name edges)
  qualifiedName : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G name)
  covers : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G edges)

/-- The universally quantified half of I's actual bound, retaining its mixed
    assignment when the witness, child or condition opens a new scope. -/
structure IndexQuery {bs fs : PureSyntaxQuotation.Ctx} {m} (Γ : Context m) (form : PureSyntaxQuotation.Fm bs fs)
    (w z j b a T S G : Fin m) where
  raw : Fin m
  result : Fin m
  quote : Derives Γ (PureQuotationSyntax.formula form w raw)
  query : Derives Γ (substituted w T S a j z b raw result)
  positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result)

def IndexQuery.map {bs fs : PureSyntaxQuotation.Ctx} {m l} {Γ : Context m} {Δ : Context l}
    {form : PureSyntaxQuotation.Fm bs fs} {w z j b a T S G}
    (q : IndexQuery Γ form w z j b a T S G) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    IndexQuery Δ form (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) :=
  ⟨r q.raw, r q.result, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move q.quote),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move q.query),
    of_eq (implication_rename _ _ _ _ _ _ r) (move q.positive)⟩

abbrev OrbitCover {m} (Γ : Context m) (w z j b a T S G : Fin m) :=
  IndexQuery Γ (orbitSide true) w z j b a T S G

def OrbitProperties.cover {m} {Γ : Context m} {w z j b a T S Q G : Fin m}
    (h : OrbitProperties Γ w z j b a T S Q G) : OrbitCover Γ w z j b a T S G :=
  ⟨h.edgesRaw, h.edges, h.edgesQuote, .conjR (.conjR h.parts), h.covers⟩

def OrbitCover.map {m l} {Γ : Context m} {Δ : Context l} {w z j b a T S G : Fin m}
    (c : OrbitCover Γ w z j b a T S G) (r : Fin m → Fin l) (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    OrbitCover Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) :=
  ⟨r c.raw, r c.result, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.quote),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.query), of_eq (implication_rename _ _ _ _ _ _ r) (move c.positive)⟩

theorem IndexQuery.with_opening {bs fs : PureSyntaxQuotation.Ctx} {F : PureSyntaxQuotation.Fm bs fs} {m} {Γ : Context m} {w z j b a T S G n next A B raw child R : Fin m}
    (cover : IndexQuery Γ F w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (o : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n next b A B raw child R G)
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (im : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      im 2 = r (o.images 2) → im 3 = r (o.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r b) (r o.scope) (r T) (r S) im) →
      IndexQuery Δ F (r w) (r z) (r j) (r o.scope) (r a) (im 8) (im 9) (r o.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o.opened
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf cover.query cover.positive
    (.conjL (.conjR o.opened)) o.guard (.conjL (.conjR (.conjL o.opened)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query) out ?_
  intro l Δ r im code zf₁ move ib jf data query positive
  exact use r im zf₁ move ib jf data ⟨r cover.raw, code,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move cover.quote), query, positive⟩

theorem OrbitCover.with_opening {m} {Γ : Context m} {w z j b a T S G n next A B raw child R : Fin m}
    (cover : OrbitCover Γ w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (o : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n next b A B raw child R G)
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (im : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      im 2 = r (o.images 2) → im 3 = r (o.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r b) (r o.scope) (r T) (r S) im) →
      OrbitCover Δ (r w) (r z) (r j) (r o.scope) (r a) (im 8) (im 9) (r o.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  IndexQuery.with_opening cover zf o out use

private theorem route_to_open_free_field {m targetWidth} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B n j U S src dest bMap fMap : Fin m} {right : Fin 10 → Fin m} {u : Nat} {v : Fin targetWidth}
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U S right))
    (boundMap : Derives Γ (.equal bMap (right 2))) (freeMap : Derives Γ (.equal fMap (right 3)))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral targetWidth j))
    (source : Derives Γ (ForcingAtomicMonoImages.route u v.val w src S))
    (recover : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ {i x y : Fin l}, Derives Δ (SyntaxNumeralSyntax.numeral u i) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r src) i x) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r dest) i y) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r bMap) (r fMap) (r z) (r b) (r z) (r B) x y)) :
    Derives Γ (ForcingAtomicMonoImages.route u v.val w dest (right 9)) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i k val zf₁ move hi hk atLeft
  have hw := of_eq (omega_rename _ r) (move (.conjL (.conjL orbit)))
  let out := StructuralListFieldSyntax.field (r w) (r (right 9)) k val
  refine eliminate_objects zf₁ 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r src)) (s i) (x 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ hw (SyntaxNumerals.range zf₁ u _ _ hw hi)) out ?_
  intro k₂ Θ s x zf₂ lift atOld
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (lift (move p))
  have iv := v.isLt
  have ni := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift hi)
  have nk := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift hk)
  have insideR := SyntaxNumerals.less zf₂ v.val targetWidth v.isLt _ _ nk (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
  have before := ForcingAtomicMonoImages.use_route _ _ _ _ _ _ _ (x 0)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass source)) ni nk (.conjR atOld)
  have last := ForcingWeakenedImages.free_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (s val) (e ∘ right)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass orbit)) insideR before
  have ren := recover e zf₂ pass ni (.conjR atOld) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift atLeft))
  let bMap := e (right 2)
  let srcFree := e fMap
  let byBound := SyntaxRenameTermSyntax.renamed (e w).castSucc (Fin.last k₂) srcFree.castSucc
    (e z).castSucc (e b).castSucc (e z).castSucc (e B).castSucc (x 0).castSucc (s val).castSucc
  let byFree := SyntaxRenameTermSyntax.renamed (e w).castSucc bMap.castSucc (Fin.last k₂)
    (e z).castSucc (e b).castSucc (e z).castSucc (e B).castSucc (x 0).castSucc (s val).castSucc
  have firstAt (i : Fin k₂) : byBound.instantiate i =
      SyntaxRenameTermSyntax.renamed (e w) i srcFree (e z) (e b) (e z) (e B) (x 0) (s val) := by
    simp only [byBound, Formula.instantiate, SyntaxRenameTermSyntax.renamed_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have nextAt (i : Fin k₂) : byFree.instantiate i =
      SyntaxRenameTermSyntax.renamed (e w) bMap i (e z) (e b) (e z) (e B) (x 0) (s val) := by
    simp only [byFree, Formula.instantiate, SyntaxRenameTermSyntax.renamed_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have br := of_eq (firstAt _) (.eqSubst byBound (pass boundMap) (of_eq (firstAt _).symm ren))
  have aligned := of_eq (nextAt _) (.eqSubst byFree (pass freeMap) (of_eq (nextAt _).symm br))
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s).symm (.conjR (.impE (.conjR last) aligned))

theorem background_after_opening_at_maps {m sourceWidth targetWidth} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B a f n j T base U S : Fin m} {left right : Fin 10 → Fin m}
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T base left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U S right))
    (boundMap : Derives Γ (.equal (left 2) (right 2))) (freeMap : Derives Γ (.equal (left 3) (right 3)))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral sourceWidth f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral targetWidth j))
    (u : Fin sourceWidth) (v : Fin targetWidth) (source : Derives Γ (ForcingAtomicMonoImages.route u.val v.val w base S)) :
    Derives Γ (ForcingAtomicMonoImages.route u.val v.val w (left 9) (right 9)) := by
  refine route_to_open_free_field zf orbit boundMap freeMap hj source ?_
  intro l Δ r zf₁ move i x y hi oldField newField
  have inside := SyntaxNumerals.less zf₁ u.val sourceWidth u.isLt _ _ hi (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
  have first := ForcingWeakenedImages.free_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ y (r ∘ left)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move ground)) inside oldField
  exact .impE (.conjL first) (.conjI inside newField)

/-- Matching tables use the same renaming for a bound operand and its
flattened free slot. -/
theorem bound_operand_after_opening {m targetWidth} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B a f n j T base U S index : Fin m} {u : Nat} (v : Fin targetWidth) {left right : Fin 10 → Fin m}
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T base left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U S right))
    (boundMap : Derives Γ (.equal (left 2) (right 2))) (freeMap : Derives Γ (.equal (left 3) (right 3)))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral targetWidth j)) (num : Derives Γ (SyntaxNumeralSyntax.numeral u index))
    (atIndex : Derives Γ (.mem index a)) (source : Derives Γ (ForcingAtomicMonoImages.route u v.val w T S)) :
    Derives Γ (ForcingAtomicMonoImages.route u v.val w (left 8) (right 9)) := by
  refine route_to_open_free_field (v := v) zf orbit boundMap freeMap hj source ?_
  intro l Δ r zf₁ move i x y hi oldField newField
  have same := SyntaxNumerals.unique zf₁ u (r index) i (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move num)) hi
  have inside : Derives Δ (.mem i (r a)) := mem_subst same (move atIndex)
  have first := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ y (r ∘ left)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move ground)) inside oldField
  exact .impE (.conjL first) (.conjI inside newField)

/-- A named bound operand and the canonical σ parameter undergo the same
term renaming, even though they occupy different lists. -/
theorem bound_name_after_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B a f n j T base U S index : Fin m} {u : Nat} {left right : Fin 10 → Fin m}
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T base left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U S right))
    (boundMap : Derives Γ (.equal (left 2) (right 2))) (freeMap : Derives Γ (.equal (left 3) (right 3)))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (num : Derives Γ (SyntaxNumeralSyntax.numeral u index))
    (atIndex : Derives Γ (.mem index a)) (source : Derives Γ (ForcingAtomicMonoImages.route u 40 w T S)) :
    Derives Γ (ForcingAtomicMonoImages.route u 40 w (left 8) (right 9)) :=
  bound_operand_after_opening zf 40 ground orbit boundMap freeMap hj num atIndex source

private theorem background_after_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B a f n j T base U S : Fin m} {left right : Fin 10 → Fin m}
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T base left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U S right))
    (boundMap : left 2 = right 2) (freeMap : left 3 = right 3)
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (u : Fin 42) (v : Fin 41) (source : Derives Γ (ForcingAtomicMonoImages.route u.val v.val w base S)) :
    Derives Γ (ForcingAtomicMonoImages.route u.val v.val w (left 9) (right 9)) :=
  background_after_opening_at_maps zf ground orbit (boundMap ▸ Derives.eqRefl _) (freeMap ▸ Derives.eqRefl _) hf hj u v source

/-- The forty background entries common to the seed and orbit, together
    with the two occurrences of the condition carrier in the seed table. -/
structure OrbitBackground {m} (Γ : Context m) (w z f j K b S : Fin m) where
  base : Fin m
  typed : Derives Γ (termList w f z b base)
  carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K base)
  fields : ∀ u : Fin 40, Derives Γ (ForcingAtomicMonoImages.route u.val u.val w base S)
  sigma : Derives Γ (ForcingAtomicMonoImages.route 41 40 w base S)

def OrbitBackground.map {m l} {Γ : Context m} {Δ : Context l} {w z f j k b S : Fin m}
    (bg : OrbitBackground Γ w z f j k b S) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OrbitBackground Δ (r w) (r z) (r f) (r j) (r k) (r b) (r S) :=
  ⟨r bg.base, of_eq (termList_rename _ _ _ _ _ r) (move bg.typed),
    of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (move bg.carrier),
    fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (bg.fields i)),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move bg.sigma)⟩

def OrbitBackground.on_orbit_table {m} {Γ : Context m} {w z f j k b S T : Fin m}
    (bg : OrbitBackground Γ w z f j k b S) (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (routes : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w S T)) : OrbitBackground Γ w z f j k b T :=
  ⟨bg.base, bg.typed, bg.carrier, fun i => ForcingAtomicMonoImages.route_compose zf hw (bg.fields i) (routes i.castSucc),
    ForcingAtomicMonoImages.route_compose zf hw bg.sigma (routes 40)⟩

/-- Both final slots contain the same parent name selected by the forcing run. -/
theorem parent_name_route {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w f j z b base K parent whole graph args updated : Fin m}
    (domain : Derives Γ (ForcingExistDomainImages.data 40 w f j z b base K parent whole graph args))
    (replacement : Derives Γ (ForcingReflexiveImages.replacement w f z b base j parent updated)) :
    Derives Γ (ForcingAtomicMonoImages.route 41 40 w updated args) := by
  apply ForcingAtomicMonoImages.intro_route zf
  intro l Δ r i d x zf₁ move hi hd read
  have arg := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move domain)
  have current := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move replacement)
  have inputs := Derives.conjL arg
  have hK := Derives.conjL (.conjR inputs)
  have hj := Derives.conjL (.conjR (.conjR inputs))
  have hf := Derives.conjL (.conjR (.conjR (.conjR inputs)))
  have atI := SyntaxNumerals.unique zf₁ 41 i (r j) hi hj
  have atD := SyntaxNumerals.unique zf₁ 40 d (r K) hd hK
  have field := Derives.impE (.conjL (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ current
    (SyntaxNumerals.less zf₁ 41 42 (by decide) _ _ hi hf))) read
  have name : Derives Δ (.equal x (r parent)) := .disjE field (.conjR (.hyp (Or.inl rfl)))
    (.botE (.impE (.conjL (.hyp (Or.inl rfl))) (add atI _)))
  exact .impE (.conjR (ForcingExistDomainImages.field_iff zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ arg
    (SyntaxNumerals.less zf₁ 40 41 (by decide) _ _ hd hj))) (.disjL (.conjI atD name))

private theorem OrbitCover.with_opening_background {bs fs : PureSyntaxQuotation.Ctx} {F : PureSyntaxQuotation.Fm bs fs} {m} {Γ : Context m} {w z j b a T S G n next A B raw child R f K : Fin m}
    (c : IndexQuery Γ F w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (o : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n next b A B raw child R G)
    (bg : OrbitBackground Γ w z f j K b S)
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (im baseIm : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      im 2 = r (o.images 2) → im 3 = r (o.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r b) (r o.scope) (r T) (r S) im) →
      IndexQuery Δ F (r w) (r z) (r j) (r o.scope) (r a) (im 8) (im 9) (r o.guard.localGuard) →
      ∀ nextBg : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r o.scope) (im 9), nextBg.base = baseIm 9 →
      baseIm 2 = im 2 → baseIm 3 = im 3 →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r o.scope) (r T) (r bg.base) baseIm) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine IndexQuery.with_opening c zf o out ?_
  intro l Δ r im zf₁ move ib jf orbit cover
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ c.query)
  refine ForcingWeakenedImages.with_tables zf₁ orbit
    (.conjI (of_eq (termList_rename _ _ _ _ _ r) (move (.conjL lists))) (of_eq (termList_rename _ _ _ _ _ r) (move bg.typed)))
    (out.rename r) ?_
  intro d Θ s baseIm zf₂ lift b2 b3 raised
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have actual := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift orbit)
  have typed := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR raised))))
  let nextBg : OrbitBackground Θ (e w) (e z) (e f) (e j) (e K) (e o.scope) (s (im 9)) :=
    ⟨baseIm 9, .conjR typed, ForcingPPLeaf.carrier_alignment_at_weakening zf₂ _ _ _ _ _ _ _ _ _ _ baseIm
      (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ e) (pass bg.carrier)) raised,
      fun u => background_after_opening zf₂ (right := s ∘ im) raised actual b2 b3
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
        u.castSucc.castSucc u.castSucc (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (bg.fields u))),
      background_after_opening zf₂ (right := s ∘ im) raised actual b2 b3
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
        (Fin.last 41) (Fin.last 40) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass bg.sigma))⟩
  exact of_eq (rename_comp out r s).symm (use e (s ∘ im) baseIm zf₂ pass (congrArg s ib) (congrArg s jf) actual
    (cover.map s lift) nextBg rfl b2 b3 raised)

theorem field_through_family {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a a₂ a₃ j b B C K T S S₂ S₃ i Y finalY : Fin m} {η child p : Fin 10 → Fin m}
    (first : Derives Γ (ForcingWeakenedImages.data w a j z b B T S η))
    (second : Derives Γ (ForcingWeakenedImages.data w a₂ j z B C (η 8) S₂ child))
    (third : Derives Γ (ForcingWeakenedImages.data w a₃ j z C K (child 8) S₃ p))
    (inRange : Derives Γ (.mem i a)) (inSecond : Derives Γ (.mem i a₂)) (inThird : Derives Γ (.mem i a₃)) (atY : Derives Γ (StructuralListFieldSyntax.field w T i Y))
    (trace_ : Derives Γ (ForcingCollectionFamilyOpening.renamedThroughFamily w z b B C K (η 2) (η 3)
      (child 2) (child 3) (p 2) (p 3) Y finalY)) :
    Derives Γ (StructuralListFieldSyntax.field w (p 8) i finalY) := by
  let out := StructuralListFieldSyntax.field w (p 8) i finalY
  refine eliminate_objects zf 1 (fun r x =>
    (SyntaxRenameTermSyntax.renamed (r w) (r (η 2)) (r (η 3)) (r z) (r b) (r z) (r B) (r Y) (x 0)).conj
      (ForcingCollectionFamilyOpening.renamedThroughSeed (r w) (r z) (r B) (r C) (r K)
        (r (child 2)) (r (child 3)) (r (p 2)) (r (p 3)) (x 0) (r finalY))) trace_ out ?_
  intro l Δ r x zf₁ move pieces
  have atFirst := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (x 0) (r ∘ η)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move first)) (move inRange)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atY))
  have field₁ := Derives.conjR (Derives.impE (.conjR atFirst) (.conjL pieces))
  refine eliminate_objects zf₁ 1 (fun s y =>
    (SyntaxRenameTermSyntax.renamed (s (r w)) (s (r (child 2))) (s (r (child 3))) (s (r z)) (s (r B))
      (s (r z)) (s (r C)) (s (x 0)) (y 0)).conj (SyntaxRenameTermSyntax.renamed (s (r w)) (s (r (p 2)))
        (s (r (p 3))) (s (r z)) (s (r C)) (s (r z)) (s (r K)) (y 0) (s (r finalY))))
    (.conjR pieces) (out.rename r) ?_
  intro k Θ s y zf₂ lift ren
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have atChild := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (y 0) (e ∘ child)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass second)) (pass inSecond)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift field₁))
  have atCondition := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (e finalY) (e ∘ p)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass third)) (pass inThird)
    (.conjR (.impE (.conjR atChild) (.conjL ren)))
  exact of_eq (rename_comp out r s).symm (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e).symm
    (.conjR (.impE (.conjR atCondition) (.conjR ren))))

private theorem with_weakened_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a j b B T S i x : Fin m} {v : Fin 10 → Fin m}
    (data_ : Derives Γ (ForcingWeakenedImages.data w a j z b B T S v)) (iw : Derives Γ (.mem i w))
    (inside : Derives Γ (.mem i a)) (source : Derives Γ (StructuralListFieldSyntax.field w T i x))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r (v 8)) (r i) y) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r B) (r x) y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 1 (fun r y => (Formula.mem (y 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r (v 8)) (r i) (y 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ (.conjL (.conjL data_)) iw) out ?_
  intro l Δ r y zf₁ move read
  have match_ := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (y 0) (r ∘ v)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move data_)) (move inside)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move source))
  exact use r (y 0) zf₁ move (.conjR read) (.impE (.conjL match_) (.conjI (move inside) (.conjR read)))

/-- The original term and its final field are linked by the three actual
    renamings used by the family witness, the child, and the condition. -/
def returnedOperand {m} (w z b B C K ib jf ub uf vb vf T i x : Fin m) : Formula m := .ex
  ((StructuralListFieldSyntax.field w.castSucc T.castSucc i.castSucc (Fin.last m)).conj
    (ForcingCollectionFamilyOpening.renamedThroughFamily w.castSucc z.castSucc b.castSucc B.castSucc C.castSucc K.castSucc
      ib.castSucc jf.castSucc ub.castSucc uf.castSucc vb.castSucc vf.castSucc x.castSucc (Fin.last m)))

theorem returnedOperand_rename {m l} (w z b B C K ib jf ub uf vb vf T i x : Fin m) (r : Fin m → Fin l) :
    (returnedOperand w z b B C K ib jf ub uf vb vf T i x).rename r =
      returnedOperand (r w) (r z) (r b) (r B) (r C) (r K) (r ib) (r jf) (r ub) (r uf) (r vb) (r vf) (r T) (r i) (r x) := by
  simp only [returnedOperand, ForcingCollectionFamilyOpening.renamedThroughFamily, Formula.rename,
    StructuralListFieldSyntax.field_rename, SyntaxRenameTermSyntax.renamed_rename, ForcingCollectionFamilyOpening.renamedThroughSeed_rename,
    Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem operand_through_family {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a a₂ a₃ j b B C K T S S₂ S₃ i x : Fin m} {η child p : Fin 10 → Fin m}
    (first : Derives Γ (ForcingWeakenedImages.data w a j z b B T S η))
    (second : Derives Γ (ForcingWeakenedImages.data w a₂ j z B C (η 8) S₂ child))
    (third : Derives Γ (ForcingWeakenedImages.data w a₃ j z C K (child 8) S₃ p))
    (iw : Derives Γ (.mem i w)) (inside : Derives Γ (.mem i a)) (inside₂ : Derives Γ (.mem i a₂)) (inside₃ : Derives Γ (.mem i a₃))
    (source : Derives Γ (StructuralListFieldSyntax.field w T i x)) :
    Derives Γ (returnedOperand w z b B C K (η 2) (η 3) (child 2) (child 3) (p 2) (p 3) (p 8) i x) := by
  let out := returnedOperand w z b B C K (η 2) (η 3) (child 2) (child 3) (p 2) (p 3) (p 8) i x
  refine with_weakened_field zf first iw inside source out ?_
  intro l Δ r y zf₁ move atY renY
  refine with_weakened_field zf₁ (v := r ∘ child)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move second)) (move iw) (move inside₂) atY (out.rename r) ?_
  intro n Θ s u zf₂ lift atU renU
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine with_weakened_field zf₂ (v := e ∘ p)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass third)) (pass iw) (pass inside₃) atU (out.rename e) ?_
  intro d Ω t v zf₃ step atV renV
  let f := t ∘ e
  have firstRen := of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (step (lift renY)))
  have secondRen := of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (step renU)
  apply of_eq (rename_comp out e t).symm
  simp only [out, returnedOperand, ForcingCollectionFamilyOpening.renamedThroughFamily, ForcingCollectionFamilyOpening.renamedThroughSeed,
    Formula.rename, StructuralListFieldSyntax.field_rename, SyntaxRenameTermSyntax.renamed_rename,
    Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]
  apply Derives.exI v
  simp only [Formula.instantiate, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, StructuralListFieldSyntax.field_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  refine Derives.conjI atV (Derives.exI (t (s y)) ?_)
  simp only [Formula.instantiate, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  refine Derives.conjI firstRen (Derives.exI (t u) ?_)
  simpa only [Formula.instantiate, Formula.rename, SyntaxRenameTermSyntax.renamed_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq, e, Function.comp_apply] using Derives.conjI secondRen renV

/-- The free table produced by the very same two renaming graphs as the seed opening. -/
structure BackgroundShift {m} (Γ : Context m) (w z size b B ib jf source target : Fin m) where
  arity : Fin m
  terms : Fin m
  images : Fin 10 → Fin m
  boundMap : images 2 = ib
  freeMap : images 3 = jf
  output : images 9 = target
  shifted : Derives Γ (ForcingWeakenedImages.data w arity size z b B terms source images)

/-- A background entry is present at offset+i in the actual wide table.
    The offset may be any internal natural; the free environment has 42 entries. -/
def BackgroundInterval {m} (Γ : Context m) (w offset width wide base : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (slot : Fin 42) (i value : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (SyntaxNumeralSyntax.numeral slot.val i) → Derives Δ (StructuralListFieldSyntax.field (r w) (r base) i value) →
    ∀ out : Formula l, (∀ {d} {Θ : Context d} (s : Fin l → Fin d) (pos : Fin d), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) → Derives Θ (.mem pos (s (r width))) →
      Derives Θ (NaturalAdditionSyntax.sum (s (r w)) (s (r offset)) (s i) pos) →
      Derives Θ (StructuralListFieldSyntax.field (s (r w)) (s (r wide)) pos (s value)) → Derives Θ (out.rename s)) →
    Derives Δ out

theorem BackgroundInterval.of_suffix {m} {Γ : Context m} {w offset width size wide base : Fin m}
    (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (length : Derives Γ (NaturalAdditionSyntax.sum w offset size width))
    (tail : Derives Γ (StructuralListProjectionSyntax.iteration false w wide offset base)) :
    BackgroundInterval Γ w offset width wide base := by
  intro l Δ r slot i value zf move num atBase out use
  have wt := of_eq (omega_rename _ r) (move hw)
  have iw := SyntaxNumerals.range zf slot.val _ _ wt num
  refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (NaturalAdditionSyntax.sum (s (r w)) (s (r offset)) (s i) (u 0)))
    (ZFArithmetic.add_exists zf _ _ _ wt (move ho) iw) out ?_
  intro d Θ s u zf₁ lift atPos
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt₁ := of_eq (omega_rename _ e) (keep hw)
  have n42 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hf)
  have ni := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift num)
  have below := Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf₁ _ _ _ _ _ _ wt₁
    (lift iw) (SyntaxNumerals.range zf₁ 42 _ _ wt₁ n42) (keep ho) (.conjR atPos)
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ e) (keep length)))) (SyntaxNumerals.less zf₁ slot.val 42 slot.isLt _ _ ni n42)
  exact use s (u 0) zf₁ lift below (.conjR atPos) (ForcingSeparationConstructible.field_from_tail zf₁ slot.val
    _ _ _ _ _ _ _ wt₁ (keep ho) ni (.conjR atPos) (of_eq (StructuralListProjectionSyntax.iteration_rename _ _ _ _ _ e) (keep tail))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift atBase)))

/-- Instantiating the family at an index prefixes its term without changing scope. -/
theorem BackgroundInterval.prefixed {m} {Γ : Context m} {w offset next a big T full head base : Fin m}
    (interval : BackgroundInterval Γ w offset a T base) (hw : Derives Γ (omega w))
    (ho : Derives Γ (.mem offset w)) (ha : Derives Γ (.mem a w))
    (stepO : Derives Γ (successor next offset)) (stepA : Derives Γ (successor big a))
    (headNat : Derives Γ (.mem head w)) (tailNat : Derives Γ (.mem T w))
    (cell : Derives Γ (StructuralListSyntax.consCode w head T full)) : BackgroundInterval Γ w next big full base := by
  intro l Δ r slot i value zf move num atBase out use
  refine interval r slot i value zf move num atBase out ?_
  intro d Θ s pos zf₁ lift posIn sumAt wideAt
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (keep hw)
  have small := StructuralListTraceOrder.member_member zf₁ _ _ _ wt (keep ha) posIn
  have iw := SyntaxNumerals.range zf₁ slot.val _ _ wt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift num))
  refine ForcingSeparationConstructible.with_next_position zf₁ wt (keep ho) iw (of_eq (successor_rename _ _ e) (keep stepO))
    (keep ha) (of_eq (successor_rename _ _ e) (keep stepA)) posIn sumAt (out.rename s) ?_
  intro n Ξ t q zf₂ send nextPos below plus
  let f := t ∘ e
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (send (keep h))
  have carry {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (send (lift h))
  have atNext := StructuralListFieldCons.successor_backward zf₂ _ _ _ _ _ _ _ (of_eq (omega_rename _ f) (pass hw))
    (pass headNat) (pass tailNat) (send small) nextPos (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ f) (pass cell))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (send wideAt))
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) q zf₂ carry below plus atNext)

theorem BackgroundInterval.weakened {m} {Γ : Context m} {w z a b B T S offset size base target : Fin m}
    {images : Fin 10 → Fin m} (interval : BackgroundInterval Γ w offset a T base)
    (wide : Derives Γ (ForcingWeakenedImages.data w a z z b B T S images))
    (shift : BackgroundShift Γ w z size b B (images 2) (images 3) base target)
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size)) :
    BackgroundInterval Γ w offset a (images 8) target := by
  intro l Δ r slot i value zf move num finalAt out use
  have hw := Derives.conjL (.conjL wide)
  have wt := of_eq (omega_rename _ r) (move hw)
  have iw := SyntaxNumerals.range zf slot.val _ _ wt num
  refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r base)) (s i) (u 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ wt iw) out ?_
  intro d Θ s u zf₁ lift oldAt
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have ni := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift num)
  have inside := SyntaxNumerals.less zf₁ slot.val 42 slot.isLt _ _ ni (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hf))
  have changeAt := ForcingWeakenedImages.free_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (s value) (e ∘ shift.images)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (keep shift.shifted)) inside (.conjR oldAt)
  simp only [Function.comp_apply, shift.boundMap, shift.freeMap, shift.output] at changeAt
  have ren := Derives.impE (.conjL changeAt) (.conjI inside (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift finalAt)))
  refine interval e slot (s i) (u 0) zf₁ keep ni (.conjR oldAt) (out.rename s) ?_
  intro n Ω t pos zf₂ step posIn sumAt wideAt
  let f := t ∘ e
  have carry {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (keep h))
  have send {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (step (lift h))
  have mapped := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (t (s value)) (f ∘ images)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ f) (carry wide)) posIn wideAt
  have renamed := of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (step ren)
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) pos zf₂ send posIn sumAt (.conjR (.impE (.conjR mapped) renamed)))

/-- Transport a ground assignment and the actual system parameters together
    across a scope change which does not prefix the wide parameter table. -/
theorem OrbitBackground.with_raised_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B offset a T nil n U S f j K : Fin m} {wide orbit : Fin 10 → Fin m}
    (bg : OrbitBackground Γ w z f j K b S) (interval : BackgroundInterval Γ w offset a T bg.base)
    (ground : Derives Γ (ForcingWeakenedImages.data w a z z b B T nil wide))
    (system : Derives Γ (ForcingWeakenedImages.data w n j z b B U S orbit))
    (sameBound : wide 2 = orbit 2) (sameFree : wide 3 = orbit 3)
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ next : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r B) (r (orbit 9)),
        BackgroundInterval Δ (r w) (r offset) (r a) (r (wide 8)) next.base → Derives Δ (out.rename r)) : Derives Γ out := by
  have lists := Derives.conjL (.conjR (.conjR (.conjL ground)))
  refine ForcingWeakenedImages.with_tables zf ground (.conjI lists bg.typed) out ?_
  intro l Δ r v zf₁ move b2 b3 data_
  let im := r ∘ wide
  have src := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move ground)
  have sys := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move system)
  have free := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)
  let next : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r B) (r (orbit 9)) :=
    ⟨v 9, .conjR (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR data_))))),
     ForcingPPLeaf.carrier_alignment_at_weakening zf₁ _ _ _ _ _ _ _ _ _ _ v
       (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (move bg.carrier)) data_,
     fun i => background_after_opening zf₁ (right := r ∘ orbit) data_ sys
       (b2.trans (congrArg r sameBound)) (b3.trans (congrArg r sameFree)) free size i.castSucc.castSucc i.castSucc
       (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (bg.fields i))),
     background_after_opening zf₁ (right := r ∘ orbit) data_ sys
       (b2.trans (congrArg r sameBound)) (b3.trans (congrArg r sameFree)) free size (Fin.last 41) (Fin.last 40)
       (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move bg.sigma))⟩
  let shift : BackgroundShift Δ (r w) (r z) (r f) (r b) (r B) (im 2) (im 3) (r bg.base) next.base :=
    ⟨r a, r T, v, b2, b3, rfl, data_⟩
  have before : BackgroundInterval Δ (r w) (r offset) (r a) (r T) (r bg.base) := by
    intro d Θ s slot i value zz lift
    exact interval (s ∘ r) slot i value zz (fun h => of_eq (rename_comp _ r s) (lift (move h)))
  apply use r zf₁ move next
  intro d Θ s
  exact before.weakened (images := im) src shift free s

/-- A concrete orbit background with its interval on a specified valid-law table.
    The native elimination may pick its base in a larger proof context. -/
structure LawBackground {m} (Γ : Context m) (w z f j K b args offset a names : Fin m) : Prop where
  run : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → ∀ out : Formula l,
    (∀ {n} {Θ : Context n} (s : Fin l → Fin n), ZFContext.Evidence Θ →
      (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      ∀ bg : OrbitBackground Θ (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s (r K)) (s (r b)) (s (r args)),
        BackgroundInterval Θ (s (r w)) (s (r offset)) (s (r a)) (s (r names)) bg.base →
        Derives Θ (out.rename s)) → Derives Δ out

theorem LawBackground.of_interval {m} {Γ : Context m} {w z f j K b args offset a names : Fin m}
    (bg : OrbitBackground Γ w z f j K b args) (interval : BackgroundInterval Γ w offset a names bg.base) :
    LawBackground Γ w z f j K b args offset a names := by
  constructor
  intro l Δ r zf move out use
  apply of_eq (Reverse.source_rename_id _)
  apply use id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) (bg.map r move)
  intro n Θ s pos i value zf₁ lift
  exact interval (s ∘ r) pos i value zf₁ (fun pr => of_eq (rename_comp _ r s) (lift (move pr)))

theorem LawBackground.map {m l} {Γ : Context m} {Δ : Context l} {w z f j K b args offset a names : Fin m}
    (h : LawBackground Γ w z f j K b args offset a names) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    LawBackground Δ (r w) (r z) (r f) (r j) (r K) (r b) (r args) (r offset) (r a) (r names) := by
  constructor
  intro n Θ s zf lift
  exact h.run (s ∘ r) zf (fun pr => of_eq (rename_comp _ r s) (lift (move pr)))

theorem LawBackground.shifted {m} {Γ : Context m} {w z f j K b B args offset a names nil ar T : Fin m}
    {wide orbit : Fin 10 → Fin m} (h : LawBackground Γ w z f j K b args offset a names)
    (ground : Derives Γ (ForcingWeakenedImages.data w a z z b B names nil wide))
    (system : Derives Γ (ForcingWeakenedImages.data w ar j z b B T args orbit))
    (sameBound : wide 2 = orbit 2) (sameFree : wide 3 = orbit 3)
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) :
    LawBackground Γ w z f j K B (orbit 9) offset a (wide 8) := by
  constructor
  intro l Δ r zf move out use
  refine h.run r zf move out ?_
  intro n Θ s zf₁ lift bg interval
  let e := s ∘ r
  have send {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (lift (move pr))
  refine bg.with_raised_table zf₁ interval (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ wide e) (send ground))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ orbit e) (send system))
    (congrArg e sameBound) (congrArg e sameFree) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (send hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (send hj)) (out.rename s) ?_
  intro d Ξ t zf₂ step next atNames
  exact of_eq (rename_comp out s t).symm
    (use (t ∘ s) zf₂ (fun pr => of_eq (rename_comp _ s t) (step (lift pr))) next atNames)

theorem LawBackground.prefixed {m} {Γ : Context m} {w z f j K b args offset next a big names full head : Fin m}
    (h : LawBackground Γ w z f j K b args offset a names) (hw : Derives Γ (omega w))
    (ho : Derives Γ (.mem offset w)) (ha : Derives Γ (.mem a w)) (stepO : Derives Γ (successor next offset))
    (stepA : Derives Γ (successor big a)) (headNat : Derives Γ (.mem head w)) (tailNat : Derives Γ (.mem names w))
    (cell : Derives Γ (StructuralListSyntax.consCode w head names full)) :
    LawBackground Γ w z f j K b args next big full := by
  constructor
  intro l Δ r zf move out use
  refine h.run r zf move out ?_
  intro n Θ s zf₁ lift bg interval
  let e := s ∘ r
  have send {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (lift (move pr))
  apply use s zf₁ lift bg
  intro d Ξ t
  exact interval.prefixed (of_eq (omega_rename _ e) (send hw)) (send ho) (send ha)
    (of_eq (successor_rename _ _ e) (send stepO)) (of_eq (successor_rename _ _ e) (send stepA)) (send headNat) (send tailNat)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (send cell)) t

theorem BackgroundInterval.opened {m} {Γ : Context m} {w z a big b T S raw body Q G size base target offset next : Fin m}
    (interval : BackgroundInterval Γ w offset a T base)
    (o : ForcingCollectionFamilyOpening.PositiveOpening Γ w z a big b T S raw body Q G)
    (shift : BackgroundShift Γ w z size b o.scope (o.images 2) (o.images 3) base target)
    (zf : ZFContext.Evidence Γ) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size)) (ho : Derives Γ (.mem offset w))
    (hn : Derives Γ (successor next offset)) : BackgroundInterval Γ w next big (o.outputs 7) target := by
  have wide := Derives.conjL (.conjR o.opened)
  have hw := Derives.conjL (.conjL wide)
  have ha := Derives.conjL (.conjL (.conjR (.conjR (.conjL wide))))
  have stepA := Derives.conjL (.conjR (.conjR (.conjL o.opened)))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL o.opened)))))))
  have op := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o.opened
  have mid : BackgroundInterval Γ w offset a (o.images 8) target := interval.weakened wide shift hf
  intro l Δ r
  exact mid.prefixed hw ho ha hn stepA (SyntaxTerms.range zf _ _ _ _ hw term) op.tailNatural op.prefixed r

/-- The second Collection embedding sends the parameter at k+2 to k+4. -/
theorem site_parameter_edge {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w n g p : Fin m} {gs ps : Fin 4 → Fin m} (hw : Derives Γ (omega w))
    (inside : Derives Γ (.mem p n)) (inside₁ : Derives Γ (.mem (ps 0) (gs 0)))
    (positions : Derives Γ (SchemaIndexSyntax.chain p ps)) (graph : Derives Γ (SchemaIndexSyntax.graph 2 w n gs g)) :
    Derives Γ (GraphSyntax.edge g (ps 1) (ps 3)) := by
  refine eliminate_objects zf 2 (fun r v => SchemaIndexSyntax.matrix 2 (r w) (r n) (r ∘ gs) (r g) v) graph _ ?_
  intro l Δ r v zf₁ move maps
  have wt := of_eq (omega_rename _ r) (move hw)
  have chain := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move positions)
  have first := Derives.conjL chain
  have second := Derives.conjL (.conjR chain)
  have third := Derives.conjL (.conjR (.conjR chain))
  have last := Derives.conjR (.conjR (.conjR chain))
  have e₀ := Derives.impE (.conjR (SchemaDoubleShiftGraph.edge_iff zf₁ _ _ _ _ _ _ _ (.conjL maps)))
    (.conjI (move inside) (SchemaDoubleShiftSyntax.intro_displacement _ _ _ first second))
  have e₁ := Derives.impE (.conjR (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ _ _ wt (.conjL (.conjR maps))))
    (.disjR (SyntaxIndexLiftSyntax.intro_shifted _ _ _ _ _ _ (move inside) e₀ first third))
  exact of_eq (GraphSyntax.edge_rename _ _ _ r).symm
    (.impE (.conjR (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ _ _ wt (.conjR (.conjR maps))))
      (.disjR (SyntaxIndexLiftSyntax.intro_shifted _ _ _ _ _ _ (move inside₁) e₁ second last)))

private theorem at_successor_scope {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w a b i : Fin m} (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w))
    (next : Derives Γ (successor b a)) (hi : Derives Γ (.mem i b)) (out : Formula m)
    (zero : Derives (Context.add (empty i) Γ) out)
    (step : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (p : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem p (r a)) →
      Derives Δ (successor (r i) p) → Derives Δ (out.rename r)) : Derives Γ out := by
  have bNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw ha next
  have iNat := StructuralListTraceOrder.member_member zf _ _ _ hw bNat hi
  apply Derives.disjE (OmegaStructureAlgebra.decomposition_at _ _ (OmegaStructureInduction.decomposition _
    (ZFContext.separation zf OmegaStructureSyntax.splitMatrix) hw) iNat) zero
  let E := OmegaStructureSyntax.predecessor w i
  refine eliminate_objects (ZFContext.add zf E) 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (successor (r i) (v 0))) (.hyp (Or.inl rfl)) out ?_
  intro l Δ r v zf₁ lift point
  have pass {F : Formula m} (h : Derives Γ F) := lift (add h E)
  exact step r (v 0) zf₁ pass (SyntaxIndexLiftOrder.predecessor_member zf₁ _ _ _ _ _
    (of_eq (omega_rename _ r) (pass hw)) (pass ha) (of_eq (successor_rename _ _ r) (pass next))
    (pass hi) (.conjR point)) (.conjR point)

private theorem fields_at_number {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (n : Nat)
    {w K T i j ix y head : Fin m} (hw : Derives Γ (omega w)) (num : Derives Γ (SyntaxNumeralSyntax.numeral n ix))
    (left : Derives Γ (StructuralListFieldSyntax.field w K ix head)) (right : Derives Γ (StructuralListFieldSyntax.field w T ix head))
    (ni : Derives Γ (SyntaxNumeralSyntax.numeral n i)) (nj : Derives Γ (SyntaxNumeralSyntax.numeral n j)) :
    Derives Γ ((StructuralListFieldSyntax.field w K i y).iff (StructuralListFieldSyntax.field w T j y)) := by
  have a := StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf n _ _ num ni) left
  have b := StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf n _ _ num nj) right
  have transfer {A B k p : Fin m} (nk : Derives Γ (SyntaxNumeralSyntax.numeral n k))
      (first : Derives Γ (StructuralListFieldSyntax.field w A k head)) (second : Derives Γ (StructuralListFieldSyntax.field w B p head)) :
      Derives Γ ((StructuralListFieldSyntax.field w A k y).imp (StructuralListFieldSyntax.field w B p y)) := by
    apply Derives.impI
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ (StructuralListFieldValues.unique (ZFContext.add zf _) _ _ _ _ _
      (add hw _) (add (SyntaxNumerals.range zf n _ _ hw nk) _) (add first _) (.hyp (Or.inl rfl))) (add second _)
  exact .conjI (transfer ni a b) (transfer nj b a)

/-- Test a second-site assignment on its two fixed binders and on the
    actual parameter positions. The source index ranges over the full object scope. -/
private theorem reads_second_site {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z one n K T g witness child : Fin m} (sc : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hn : Derives Γ (.mem n w)) (chain : Derives Γ (SchemaIndexSyntax.chain n sc))
    (graph : Derives Γ (SchemaIndexSyntax.graph 2 w n sc g))
    (k₀ : Derives Γ (StructuralListFieldSyntax.field w K z witness)) (t₀ : Derives Γ (StructuralListFieldSyntax.field w T z witness))
    (k₁ : Derives Γ (StructuralListFieldSyntax.field w K one child)) (t₁ : Derives Γ (StructuralListFieldSyntax.field w T one child))
    (parameter : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (k y : Fin l) (pos : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem k (r n)) →
      Derives Δ (SchemaIndexSyntax.chain k pos) → Derives Δ ((StructuralListFieldSyntax.field (r w) (r K) (pos 1) y).iff
        (StructuralListFieldSyntax.field (r w) (r T) (pos 3) y))) : Derives Γ (ForcingCollectionFields.reads w g K T) := by
  refine ForcingCollectionFields.intro_edges zf _ _ _ _ ?_
  intro l Δ r i j y zf₁ move edge
  let out := (StructuralListFieldSyntax.field (r w) (r K) i y).iff (StructuralListFieldSyntax.field (r w) (r T) j y)
  have wt := of_eq (omega_rename _ r) (move hw)
  have gr := of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ r) (move graph)
  have ch := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain)
  have map := SchemaIndexFacts.graph_map 2 _ _ (r ∘ sc) _ gr
  have inside := SyntaxIndexMapSyntax.edge_source zf₁ _ _ _ _ _ _ map edge
  have s₀ := Derives.conjL ch
  have s₁ := Derives.conjL (.conjR ch)
  have full := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₁).base.extensionality wt (move hn) s₀
  refine at_successor_scope zf₁ wt full s₁ inside out ?_ ?_
  · let E := empty i
    have zi : Derives (Context.add E Δ) E := .hyp (Or.inl rfl)
    have zj := Derives.impE (.conjL (SchemaIndexFacts.graph_zero_iff (ZFContext.add zf₁ E) 2 _ _ (r ∘ sc) _ i j
      (add wt E) (add gr E) zi)) (add edge E)
    exact fields_at_number (ZFContext.add zf₁ E) 0 (add wt E) (add (of_eq (empty_rename _ r) (move hz)) E)
      (add (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move k₀)) E)
      (add (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move t₀)) E) zi zj
  intro d Θ s p zf₂ lift pi si
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt₂ := of_eq (omega_rename _ e) (pass hw)
  have ch₂ := of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)
  refine at_successor_scope zf₂ wt₂ (pass hn) (.conjL ch₂) pi (out.rename s) ?_ ?_
  · let E := empty p
    have num := SyntaxNumeralSyntax.intro_succ 0 (s i) p (Derives.hyp (Γ := Context.add E Θ) (Or.inl rfl)) (add si E)
    have rel := SchemaIndexHead.one_iff (ZFContext.add zf₂ E) true _ _ (e ∘ sc) (e g) (s i) (s j)
      (add wt₂ E) (add (pass hn) E) (.conjI (add ch₂ E) (add (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ e) (pass graph)) E)) num
    have same := Derives.impE (.conjL rel) (add (of_eq (GraphSyntax.edge_rename _ _ _ s) (lift edge)) E)
    have nj := SyntaxNumeralSyntax.output_subst 1 _ _ (eq_symm same) num
    simpa only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename, e, Function.comp_apply] using
      (fields_at_number (y := s y) (ZFContext.add zf₂ E) 1 (add wt₂ E)
        (add (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1)) E)
        (add (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass k₁)) E)
        (add (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass t₁)) E) num nj)
  intro a Ξ t k zf₃ up kn sp
  let f := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (up (pass h))
  have wt₃ := of_eq (omega_rename _ f) (keep hw)
  have inc := of_eq (successor_rename _ _ t) (up si)
  have natI := StructuralListTraceOrder.member_member zf₃ _ _ _ wt₃
    (keep (Derives.conjL (.conjL (SchemaIndexFacts.graph_map 2 _ _ sc _ graph)))) (up (lift inside))
  let o := (out.rename s).rename t
  refine eliminate_objects zf₃ 1 (fun u v => (Formula.mem (v 0) (u (f w))).conj (successor (v 0) (u (t (s i)))))
    (.impE (OmegaSyntax.step_at _ _ (.conjL wt₃)) natI) o ?_
  intro b Ω u third zf₄ send after
  refine eliminate_objects zf₄ 1 (fun h v => (Formula.mem (v 0) (h (u (f w)))).conj (successor (v 0) (h (third 0))))
    (.impE (OmegaSyntax.step_at _ _ (.conjL (of_eq (omega_rename _ u) (send wt₃)))) (.conjL after)) (o.rename u) ?_
  intro c Λ h fourth zf₅ carry last
  let a' := h ∘ u
  let a₀ := a' ∘ t ∘ s
  let μ := a' ∘ f
  let ps : Fin 4 → Fin c := Fin.cases (a' (t p)) (SyntaxAtomSyntax.three (a' (t (s i))) (h (third 0)) (fourth 0))
  have fromΞ {F : Formula a} (pr : Derives Ξ F) := of_eq (rename_comp F u h) (carry (send pr))
  have fromΔ {F : Formula l} (pr : Derives Δ F) : Derives Λ (F.rename a₀) :=
    of_eq (rename_comp F s (a' ∘ t)) (of_eq (rename_comp (F.rename s) t a') (fromΞ (up (lift pr))))
  have fromΓ {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F f a') (fromΞ (keep pr))
  have steps : Derives Λ (SchemaIndexSyntax.chain (a' k) ps) := .conjI (of_eq (successor_rename _ _ a') (fromΞ sp))
    (.conjI (of_eq (successor_rename _ _ a') (fromΞ inc)) (.conjI (of_eq (successor_rename _ _ h) (carry (.conjR after))) (.conjR last)))
  have state : Derives Λ (SchemaIndexSyntax.state 2 (μ w) (μ n) (μ ∘ sc) (μ g)) :=
    .conjI (of_eq (SchemaIndexSyntax.chain_rename _ _ μ) (fromΓ chain)) (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ μ) (fromΓ graph))
  have expected := Derives.impE (.conjR (SchemaIndexTail.collection_graph zf₅ true _ _ (μ ∘ sc) _ (a' k)
    (ps 0) (ps 1) (ps 1) (ps 2) (ps 3) (of_eq (omega_rename _ μ) (fromΓ hw)) (fromΓ hn) state (fromΞ kn)
    (.conjL steps) (.conjL (.conjR steps)) (.conjL (.conjR (.conjR steps))) (.conjR (.conjR (.conjR steps)))))
    (SchemaDoubleShiftSyntax.intro_displacement _ _ _ (.conjL steps) (.conjL (.conjR steps)))
  have same := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic zf₅).base.extensionality
    (.conjL (.conjR (SchemaIndexFacts.graph_map 2 _ _ (μ ∘ sc) _ (.conjR state)))) expected
    (of_eq (GraphSyntax.edge_rename _ _ _ a₀) (fromΔ edge))
  have fields := parameter μ (a' k) (a₀ y) ps zf₅ fromΓ (fromΞ kn) steps
  have transport : Derives Λ ((StructuralListFieldSyntax.field (μ w) (μ K) (ps 1) (a₀ y)).iff
      (StructuralListFieldSyntax.field (μ w) (μ T) (a₀ j) (a₀ y))) :=
    .conjI (.impI (StructuralListFieldSyntax.index_subst _ _ _ _ _ (add same _) (.impE (add (.conjL fields) _) (.hyp (Or.inl rfl)))))
      (.impI (.impE (add (.conjR fields) _) (StructuralListFieldSyntax.index_subst _ _ _ _ _ (add (eq_symm same) _) (.hyp (Or.inl rfl)))))
  change Derives Λ ((StructuralListFieldSyntax.field (h (u (t (s (r w))))) (h (u (t (s (r K))))) (h (u (t (s i)))) (h (u (t (s y))))).iff
    (StructuralListFieldSyntax.field (h (u (t (s (r w))))) (h (u (t (s (r T))))) (h (u (t (s j)))) (h (u (t (s y)))))) at transport
  simpa only [o, out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename] using transport

/-- Read each original parameter at its second-site position, after the two names and the two omitted slots. -/
def SecondParameterFields {m} (Γ : Context m) (w count A B : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (k y : Fin l) (pos : Fin 4 → Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (.mem k (r count)) → Derives Δ (SchemaIndexSyntax.chain k pos) →
    Derives Δ ((StructuralListFieldSyntax.field (r w) (r A) (pos 3) y).iff
      (StructuralListFieldSyntax.field (r w) (r B) (pos 3) y))

theorem second_query_at_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f count matrix b A B S Q P eta child one : Fin m} {sc : Fin 4 → Fin m}
    (compare : ForcingCollectionAssignment.AtSecondSite Γ w z f count matrix sc)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hn : Derives Γ (.mem count w)) (chain : Derives Γ (SchemaIndexSyntax.chain count sc))
    (a₀ : Derives Γ (StructuralListFieldSyntax.field w A z eta)) (b₀ : Derives Γ (StructuralListFieldSyntax.field w B z eta))
    (a₁ : Derives Γ (StructuralListFieldSyntax.field w A one child)) (b₁ : Derives Γ (StructuralListFieldSyntax.field w B one child))
    (parameters : SecondParameterFields Γ w count A B)
    (left : Derives Γ (substituted w A S (sc 3) f z b matrix Q)) (right : Derives Γ (substituted w B S (sc 3) f z b matrix P)) :
    Derives Γ (.equal Q P) := by
  refine compare id b A B S Q P zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) ?_ left right
  intro l Δ r g K fresh move graph reads
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have num := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)
  have ch := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain)
  have zeroEdge := Derives.impE (.conjR (SchemaIndexFacts.graph_zero_iff fresh 2 _ _ (r ∘ sc) _ _ _ wt graph zero)) zero
  have oneEdge := Derives.impE (.conjR (SchemaIndexHead.one_iff fresh true _ _ (r ∘ sc) _ _ _ wt (move hn) (.conjI ch graph) num)) (.eqRefl _)
  have head {i x : Fin m} (field : Derives Γ (StructuralListFieldSyntax.field w A i x))
      (edge : Derives Δ (GraphSyntax.edge g (r i) (r i))) := Derives.impE
    (.conjR (ForcingCollectionFields.at_edge _ _ _ _ _ _ _ reads edge)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move field))
  refine reads_second_site fresh (r ∘ sc) wt zero num (move hn) ch graph (head a₀ zeroEdge)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move b₀)) (head a₁ oneEdge)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move b₁)) ?_
  intro n Θ s k y pos zf₁ up inside steps
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have nc := pass hn
  have small := StructuralListTraceOrder.member_member zf₁ _ _ _ om nc inside
  have next := SyntaxIndexLiftOrder.successor_member zf₁ _ _ _ _ _ om small nc inside (.conjL steps)
    (.conjL (of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)))
  have edge := site_parameter_edge zf₁ om inside next steps (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ s) (up graph))
  exact SyntaxTypeLocalTransfer.iff_trans (ForcingCollectionFields.at_edge _ _ _ _ _ _ y
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ s) (up reads)) edge)
    (parameters e k y pos zf₁ pass inside steps)

/-- Read the same 42 background fields on the actual returned-witness column.
    Both offsets include the full internal parameter count. -/
theorem BackgroundInterval.second_site {m} {Γ : Context m} {w z b g T base size count wideCount oldWidth : Fin m}
    {sc gs : Fin 4 → Fin m} (interval : BackgroundInterval Γ w (sc 3) oldWidth T base)
    (col : ForcingSchemaSeparation.Column Γ w (gs 1) (gs 3) z b g T)
    (graph : Derives Γ (SchemaIndexSyntax.graph 2 w wideCount gs g))
    (hw : Derives Γ (omega w)) (hc : Derives Γ (.mem count w)) (hn : Derives Γ (.mem wideCount w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size)) (width : Derives Γ (NaturalAdditionSyntax.sum w count size wideCount))
    (chain : Derives Γ (SchemaIndexSyntax.chain count sc)) (wide : Derives Γ (SchemaIndexSyntax.chain wideCount gs)) :
    BackgroundInterval Γ w (sc 1) (gs 1) col.direct base := by
  intro l Δ r slot i value zf move num atBase out use
  refine interval r slot i value zf move num atBase out ?_
  intro d Θ s full zf₁ lift _ atFull field
  let a := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt := of_eq (omega_rename _ a) (pass hw)
  have ni := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift num)
  have iw := SyntaxNumerals.range zf₁ slot.val _ _ wt ni
  refine eliminate_objects zf₁ 1 (fun t u => (Formula.mem (u 0) (t (a w))).conj
    (NaturalAdditionSyntax.sum (t (a w)) (t (a count)) (t (s i)) (u 0)))
    (ZFArithmetic.add_exists zf₁ _ _ _ wt (pass hc) iw) (out.rename s) ?_
  intro n Ξ t u zf₂ step atZero
  let e := t ∘ a
  have lift₁ {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F a t) (step (pass h))
  have wt₁ := of_eq (omega_rename _ e) (lift₁ hw)
  refine eliminate_objects zf₂ 5 (fun f v => SchemaIndexSyntax.state 2 (f (e w)) (f (u 0))
    (fun k => v k.castSucc) (v (Fin.last 4))) (SchemaIndexScopes.exists_state zf₂ 2 _ _ wt₁ (.conjL atZero))
    ((out.rename s).rename t) ?_
  intro j Ω f v zf₃ send seq
  let h := f ∘ e
  let k := f ∘ t ∘ s
  let ps : Fin 4 → Fin j := fun x => v x.castSucc
  have keep {F : Formula m} (dF : Derives Γ F) := of_eq (rename_comp F e f) (send (lift₁ dF))
  have through {F : Formula l} (dF : Derives Δ F) : Derives Ω (F.rename k) :=
    of_eq (rename_comp F s (f ∘ t)) (of_eq (rename_comp (F.rename s) t f) (send (step (lift dF))))
  have ω' := of_eq (omega_rename _ h) (keep hw)
  have iNat := send (step iw)
  have sum₀ := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ f) (send (.conjR atZero))
  have n42 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ h) (keep hf)
  have small := SyntaxNumerals.less zf₃ slot.val 42 slot.isLt _ _
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ k) (through num)) n42
  have inside := Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf₃ _ _ _ _ _ _ ω'
    iNat (SyntaxNumerals.range zf₃ 42 _ _ ω' n42) (keep hc) sum₀
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ h) (keep width)))) small
  have p : Derives Ω (SchemaIndexSyntax.chain (f (u 0)) ps) := .conjL seq
  have c := of_eq (SchemaIndexSyntax.chain_rename _ _ h) (keep chain)
  have gsc := of_eq (SchemaIndexSyntax.chain_rename _ _ h) (keep wide)
  have nextNat {x y : Fin j} (hx : Derives Ω (.mem x (h w))) (suc : Derives Ω (successor y x)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₃).base.extensionality ω' hx suc
  have shift {x y old new : Fin j} (hx : Derives Ω (.mem x (h w))) (suc : Derives Ω (successor y x))
      (sumAt : Derives Ω (NaturalAdditionSyntax.sum (h w) x (k i) old)) (inc : Derives Ω (successor new old)) :=
    NaturalAdditionShift.shift_at (ZFContext.arithmetic zf₃) _ _ _ _ _ _ (ZFContext.recAdd zf₃)
      (ZFContext.separation zf₃ NaturalAdditionShift.matrix) ω' hx suc iNat sumAt inc
  have pos₁ := shift (keep hc) (.conjL c) sum₀ (.conjL p)
  have nat₁ := nextNat (keep hc) (.conjL c)
  have pos₂ := shift nat₁ (.conjL (.conjR c)) pos₁ (.conjL (.conjR p))
  have nat₂ := nextNat nat₁ (.conjL (.conjR c))
  have pos₃ := shift nat₂ (.conjL (.conjR (.conjR c))) pos₂ (.conjL (.conjR (.conjR p)))
  have pos₄ := shift (nextNat nat₂ (.conjL (.conjR (.conjR c)))) (.conjR (.conjR (.conjR c))) pos₃
    (.conjR (.conjR (.conjR p)))
  have inside₁ := SyntaxIndexLiftOrder.successor_member zf₃ _ _ _ _ _ ω' (send (.conjL atZero)) (keep hn) inside
    (.conjL p) (.conjL gsc)
  have inside₂ := SyntaxIndexLiftOrder.successor_member zf₃ _ _ _ _ _ ω' (nextNat (send (.conjL atZero)) (.conjL p))
    (nextNat (keep hn) (.conjL gsc)) inside₁ (.conjL (.conjR p)) (.conjL (.conjR gsc))
  have renameLast {F : Formula d} (dF : Derives Θ F) := of_eq (rename_comp F t f) (send (step dF))
  have eq := ZFArithmetic.add_unique zf₃ _ _ _ _ _ ω' iNat
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ (f ∘ t)) (renameLast atFull)) pos₄
  have found := StructuralListFieldSyntax.index_subst _ _ _ _ _ eq
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (f ∘ t)) (renameLast field))
  have edge := site_parameter_edge zf₃ ω' inside inside₁ p (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ h) (keep graph))
  have read := ForcingSchemaSeparation.projected_field zf₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (col.map h keep).data edge found
  exact of_eq (rename_comp (out.rename s) t f).symm (of_eq (rename_comp out s (f ∘ t)).symm
    (use k (ps 1) zf₃ through inside₂ pos₂ read))

/-- The free column is the entire saved background list, including its two
    distinguished slots. The parameter offset can be nonstandard. -/
theorem BackgroundInterval.projected_table {m} {Γ : Context m} {w z a f A B c raw b T base width : Fin m}
    (interval : BackgroundInterval Γ w a width T base) (zf : ZFContext.Evidence Γ)
    (row : ForcingSchemaSeparation.Relocated Γ w z A a f B f c raw)
    (col : ForcingSchemaSeparation.Column Γ w f B z b row.free T) (hw : Derives Γ (omega w))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (len : Derives Γ (StructuralListLengthSyntax.hasLength w base f)) :
    Derives Γ (.equal col.direct base) := by
  let field := @StructuralListFieldSyntax.field
  have typed := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  apply StructuralListCodeInduction.unique zf _ _ _ _ hw (.conjR (.conjL (.conjR (.conjR typed)))) len
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let x := slot (m := m) 2 1
  let M := Formula.mem i (r f)
  let out := (field (r w) (r col.direct) i x).iff (field (r w) (r base) i x)
  let zf₁ := HornBinderRules.zf_body 2 zf M
  have move {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 2 h M
  have inside : Derives (Context.add M (raisedContext 2 Γ)) M := .hyp (Or.inl rfl)
  have wt := of_eq (omega_rename _ r) (move hw)
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ wt (move (.conjL typed)) inside
  have below := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff zf₁ 42 (r f) i
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move size)))) inside
  apply Derives.impE (SyntaxPositionSyntax.below_imp 42 i out ?_) below
  intro j
  apply Derives.impI
  let N := SyntaxNumeralSyntax.numeral j.val i
  let zf₂ := ZFContext.add zf₁ N
  have lift {F : Formula m} (h : Derives Γ F) := add (move h) N
  have num : Derives (Context.add N (Context.add M (raisedContext 2 Γ))) N := .hyp (Or.inl rfl)
  refine eliminate_objects zf₂ 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (field (s (r w)) (s (r base)) (s i) (u 0)))
    (StructuralListFieldValues.exists_value zf₂ _ _ _ (add wt N) (add iw N)) out ?_
  intro l Δ s u zf₃ step found
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (lift h))
  refine interval e j (s i) (u 0) zf₃ keep (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step num))
    (.conjR found) (out.rename s) ?_
  intro n Θ t pos zf₄ carry _ sumAt wideAt
  let h := t ∘ e
  have pass {F : Formula m} (hF : Derives Γ F) := of_eq (rename_comp F e t) (carry (keep hF))
  have ω' := of_eq (omega_rename _ h) (pass hw)
  have nat := carry (step (add iw N))
  have projected := ForcingSchemaSeparation.relocated_interval_field zf₄ (row.map h pass) (col.map h pass) _ _ _
    (carry (step (add inside N))) sumAt wideAt
  have original := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (carry (.conjR found))
  have transfer {U V : Fin n} (inU : Derives Θ (field (h w) U (t (s i)) (t (u 0))))
      (inV : Derives Θ (field (h w) V (t (s i)) (t (u 0)))) :
      Derives Θ ((field (h w) U (t (s i)) (t (s x))).imp (field (h w) V (t (s i)) (t (s x)))) := by
    apply Derives.impI
    let premise := field (h w) U (t (s i)) (t (s x))
    have same := StructuralListFieldValues.unique (ZFContext.add zf₄ premise) _ _ _ _ _
      (add ω' premise) (add nat premise) (add inU premise) (.hyp (Or.inl rfl))
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ same (add inV premise)
  simpa only [out, field, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename,
    ForcingSchemaSeparation.Column.map, h, e, Function.comp_apply] using
    (Derives.conjI (transfer projected original) (transfer original projected))

/-- At every internal parameter, the redirected name query and the valid-index
    law read the same term after removing their actual binders. -/
theorem initial_parameter_field {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b T L R condition child witness index : Fin l}
    (leaf : ForcingCollectionSeeds.LeafQueries row Δ r b T L R)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    {lawTable indexTable D childTable g i value : Fin l} (pos : Fin 4 → Fin l)
    (idxNat : Derives Δ (.mem index (r w))) (lawNat : Derives Δ (.mem lawTable (r w)))
    (idxCell : Derives Δ (StructuralListSyntax.consCode (r w) index lawTable indexTable))
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) b g D)
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) g))
    (firstCell : Derives Δ (StructuralListSyntax.consCode (r w) witness indexTable D))
    (childCell : Derives Δ (StructuralListSyntax.consCode (r w) child col.direct childTable))
    (condCell : Derives Δ (StructuralListSyntax.consCode (r w) condition childTable T))
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (hf : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hc : Derives Δ (.mem (r count) (r w)))
    (wn : Derives Δ (.mem witness (r w))) (cn : Derives Δ (.mem child (r w))) (pn : Derives Δ (.mem condition (r w)))
    (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc))) (hi : Derives Δ (.mem i (r count)))
    (steps : Derives Δ (SchemaIndexSyntax.chain i pos)) :
    Derives Δ ((StructuralListFieldSyntax.field (r w) leaf.names.direct (pos 3) value).iff
      (StructuralListFieldSyntax.field (r w) lawTable (pos 1) value)) := by
  have next {x y : Fin l} (nat : Derives Δ (.mem x (r w))) (suc : Derives Δ (successor y x)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw nat suc
  have inc := @SyntaxIndexLiftOrder.successor_member l Δ zf (r w)
  have s₀ := Derives.conjL steps
  have s₁ := Derives.conjL (.conjR steps)
  have s₂ := Derives.conjL (.conjR (.conjR steps))
  have s₃ := Derives.conjR (.conjR (.conjR steps))
  have c₀ := Derives.conjL chain
  have c₁ := Derives.conjL (.conjR chain)
  have c₂ := Derives.conjL (.conjR (.conjR chain))
  have c₃ := Derives.conjR (.conjR (.conjR chain))
  have ni := StructuralListTraceOrder.member_member zf _ _ _ hw hc hi
  have n₀ := next ni s₀
  have n₁ := next n₀ s₁
  have n₂ := next n₁ s₂
  have n₃ := next n₂ s₃
  have p₀ := inc _ _ _ _ hw ni hc hi s₀ c₀
  have p₁ := inc _ _ _ _ hw n₀ (next hc c₀) p₀ s₁ c₁
  have p₂ := inc _ _ _ _ hw n₁ (next (next hc c₀) c₁) p₁ s₂ c₂
  have p₃ := inc _ _ _ _ hw n₂ (next (next (next hc c₀) c₁) c₂) p₂ s₃ c₃
  have wide := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain)
  have zeroNat := OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic zf).base.extensionality hw hz
  have larger := Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf _ _ _ _ _ _ hw zeroNat
    (SyntaxNumerals.range zf 42 _ _ hw hf) hc (ZFArithmetic.add_zero zf _ _ _ hw hc hz)
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.parameters)))) (SyntaxNumerals.less zf 0 42 (by decide) _ _ hz hf)
  have inWide := NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ hw (move row.countNat) (.disjR hi) larger
  have edge := site_parameter_edge (gs := r ∘ row.gs) zf hw inWide (inc _ _ _ _ hw ni (move row.countNat) inWide s₀ (.conjL wide)) steps site
  have ne : Derives Δ (.neg (.equal (pos 3) (r z))) := by
    apply Derives.impI
    exact .impE (add (empty_at (r z) (pos 2) hz) _) (UnorderedPairLogic.mem_container_subst _ _ _
      (.hyp (Or.inl rfl)) (add (InsertLogic.new_member _ _ _ s₃) _))
  have law : Derives Δ (ForcingSchemaSeparation.freeValue (r w) (r z) (r z) (r row.two) (pos 3) (pos 3)) :=
    .conjI (.impI (.botE (.impE (add ne _) (.hyp (Or.inl rfl)))))
      (.impI (add (NaturalArithmeticBounds.add_zero_left zf _ _ _ hw hz n₃) _))
  have projected := leaf.bound_field zf move hw _ _ value p₃ law
  have typed := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  have colNat := Derives.conjL (.conjL (.conjR (.conjR typed)))
  have strip {h t u k s : Fin l} (hn : Derives Δ (.mem h (r w))) (tn : Derives Δ (.mem t (r w)))
      (kn : Derives Δ (.mem k (r w))) (succ : Derives Δ (successor s k))
      (cell : Derives Δ (StructuralListSyntax.consCode (r w) h t u)) :=
    StructuralListFieldCons.successor_iff zf _ _ _ _ _ _ value hw hn tn kn succ cell
  exact SyntaxTypeLocalTransfer.iff_trans projected (SyntaxTypeLocalTransfer.iff_trans
    (strip pn (StructuralConsCore.range zf _ _ _ _ hw childCell) n₂ s₃ condCell) (SyntaxTypeLocalTransfer.iff_trans
    (strip cn colNat n₁ s₂ childCell) (SyntaxTypeLocalTransfer.iff_trans (col.field_iff zf _ _ value hw n₁ n₃ edge)
      (SyntaxTypeLocalTransfer.iff_trans (strip wn (StructuralConsCore.range zf _ _ _ _ hw idxCell) n₂ s₃ firstCell)
        (strip idxNat lawNat n₁ s₂ idxCell)))))

/-- The valid-law table has two binders in front of the parent's parameters.
    The upper bound records that each field survives an actual table weakening. -/
def LawParameters {m} (Γ : Context m) (w n a params law : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i u v y : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem i (r n)) →
    Derives Δ (successor u i) → Derives Δ (successor v u) →
    Derives Δ (.mem v (r a)) ∧ Derives Δ ((StructuralListFieldSyntax.field (r w) (r params) i y).iff
      (StructuralListFieldSyntax.field (r w) (r law) v y))

theorem LawParameters.of_cells {m} {Γ : Context m} {w n width big a params tail mid law x V : Fin m}
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hwidth : Derives Γ (.mem width w))
    (lt : Derives Γ (.mem n width)) (s₀ : Derives Γ (successor big width)) (s₁ : Derives Γ (successor a big))
    (pair : ForcingCollectionFields.Pair Γ w x V tail mid law) (nx : Derives Γ (.mem x w)) (nv : Derives Γ (.mem V w))
    (front : Derives Γ (StructuralListCodeSyntax.agree w n params tail)) : LawParameters Γ w n a params law := by
  intro l Δ r i u v y zf move hi su sv
  have wt := of_eq (omega_rename _ r) (move hw)
  have ni := StructuralListTraceOrder.member_member zf _ _ _ wt (move hn) hi
  have bound := NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ wt (move hwidth) (.disjR hi) (move lt)
  have next := of_eq (successor_rename _ _ r) (move s₀)
  have nu := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality wt ni su
  have bigNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality wt (move hwidth) next
  have iu := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ wt ni (move hwidth) bound su next
  have iv := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ wt nu bigNat iu sv (of_eq (successor_rename _ _ r) (move s₁))
  have p := pair.map r move
  have drop := SyntaxTypeLocalTransfer.iff_trans (StructuralListFieldCons.successor_iff zf _ _ _ _ _ _ y wt
    (move nv) p.headNat nu sv p.second) (StructuralListFieldCons.successor_iff zf _ _ _ _ _ _ y wt (move nx) p.tailNat ni su p.first)
  exact ⟨iv, SyntaxTypeLocalTransfer.iff_trans (StructuralListCodeSyntax.agree_at _ _ _ _ _ _
    (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ r) (move front)) hi) (.conjI (.conjR drop) (.conjL drop))⟩

theorem LawParameters.raised {m} {Γ : Context m} {w z n a b B params law S U : Fin m} {im src : Fin 10 → Fin m}
    (fields : LawParameters Γ w n a params law)
    (whole : Derives Γ (ForcingWeakenedImages.data w a z z b B law S im))
    (part : Derives Γ (ForcingWeakenedImages.data w n z z b B params U src))
    (boundMap : src 2 = im 2) (freeMap : src 3 = im 3) :
    LawParameters Γ w n a (src 8) (im 8) := by
  intro l Δ r i u v y zf move hi su sv
  have inside := (fields r i u v y zf move hi su sv).1
  refine ⟨inside, ?_⟩
  have hw := of_eq (omega_rename _ r) (move (.conjL (.conjL part)))
  have nat := StructuralListTraceOrder.member_member zf _ _ _ hw (move (.conjL (.conjL (.conjR (.conjR (.conjL part)))))) hi
  let out := (StructuralListFieldSyntax.field (r w) (r (src 8)) i y).iff (StructuralListFieldSyntax.field (r w) (r (im 8)) v y)
  refine eliminate_objects zf 1 (fun t x => (Formula.mem (x 0) (t (r w))).conj
    (StructuralListFieldSyntax.field (t (r w)) (t (r params)) (t i) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw nat) out ?_
  intro k Θ t x zf₁ up oldField
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (up (move h))
  obtain ⟨_, both⟩ := fields e (t i) (t u) (t v) (x 0) zf₁ pass (up hi)
    (of_eq (successor_rename _ _ t) (up su)) (of_eq (successor_rename _ _ t) (up sv))
  have left := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (t y) (e ∘ src)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass part)) (up hi) (.conjR oldField)
  have right := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (t y) (e ∘ im)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass whole)) (up inside)
    (.impE (.conjL both) (.conjR oldField))
  simp only [Function.comp_apply, boundMap, freeMap] at left right
  simp only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename]
  exact .conjI (.impI (.conjR (.impE (add (.conjR right) _) (.impE (add (.conjL left) _)
    (.conjI (add (up hi) _) (.hyp (Or.inl rfl))))))) (.impI (.conjR (.impE (add (.conjR left) _)
      (.impE (add (.conjL right) _) (.conjI (add (up inside) _) (.hyp (Or.inl rfl)))))))

/-- The V cell is present before the family opening and the Y cell is added
    afterwards. Read both real cells at arbitrary internal successor indices. -/
theorem LawParameters.at_family {m} {Γ : Context m} {w z n width big ar b B params wide V mid Y law S U : Fin m}
    {im src : Fin 10 → Fin m}
    (front : Derives Γ (StructuralListCodeSyntax.agree w n params wide))
    (below : Derives Γ (.mem n width)) (wideList : Derives Γ (termList w width z b wide))
    (first : Derives Γ (successor big width)) (second : Derives Γ (successor ar big))
    (vNat : Derives Γ (.mem V w)) (vCell : Derives Γ (StructuralListSyntax.consCode w V wide mid))
    (whole : Derives Γ (ForcingWeakenedImages.data w big z z b B mid S im))
    (part : Derives Γ (ForcingWeakenedImages.data w n z z b B params U src))
    (bm : src 2 = im 2) (fm : src 3 = im 3)
    (yNat : Derives Γ (.mem Y w)) (restNat : Derives Γ (.mem (im 8) w))
    (yCell : Derives Γ (StructuralListSyntax.consCode w Y (im 8) law)) :
    LawParameters Γ w n ar (src 8) law := by
  intro l Δ r k u v y zf move inside su sv
  have wt := of_eq (omega_rename _ r) (move (.conjL (.conjL part)))
  have hn := move (.conjL (.conjL (.conjR (.conjR (.conjL part)))))
  have kn := StructuralListTraceOrder.member_member zf _ _ _ wt hn inside
  have kw := NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ wt (move (.conjL wideList)) (.disjR inside) (move below)
  have ub := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ wt kn (move (.conjL wideList)) kw su
    (of_eq (successor_rename _ _ r) (move first))
  have un := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality wt kn su
  have bn := move (.conjL (.conjL (.conjR (.conjR (.conjL whole)))))
  have va := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ wt un bn ub sv (of_eq (successor_rename _ _ r) (move second))
  refine ⟨va, ?_⟩
  let out := (StructuralListFieldSyntax.field (r w) (r (src 8)) k y).iff (StructuralListFieldSyntax.field (r w) (r law) v y)
  refine eliminate_objects zf 1 (fun t x => (Formula.mem (x 0) (t (r w))).conj
    (StructuralListFieldSyntax.field (t (r w)) (t (r params)) (t k) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ wt kn) out ?_
  intro d Θ t x fresh up oldAt
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (up (move h))
  have hw := of_eq (omega_rename _ e) (pass (.conjL (.conjL part)))
  have atWide := Derives.impE (.conjL (StructuralListCodeSyntax.agree_at _ _ _ _ _ _
    (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ e) (pass front)) (up inside))) (.conjR oldAt)
  have atV := StructuralListFieldCons.successor_backward fresh _ _ _ _ _ _ _ hw (pass vNat)
    (pass (.conjL (.conjL (.conjR (.conjR wideList))))) (up kn) (of_eq (successor_rename _ _ t) (up su))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass vCell)) atWide
  have left := ForcingWeakenedImages.bound_field_iff fresh _ _ _ _ _ _ _ _ _ _ (t y) (e ∘ src)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass part)) (up inside) (.conjR oldAt)
  have right := ForcingWeakenedImages.bound_field_iff fresh _ _ _ _ _ _ _ _ _ _ (t y) (e ∘ im)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass whole)) (up ub) atV
  have strip := StructuralListFieldCons.successor_iff fresh _ _ _ _ _ _ (t y) hw (pass yNat) (pass restNat) (up un)
    (of_eq (successor_rename _ _ t) (up sv)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass yCell))
  simp only [Function.comp_apply, bm, fm] at left right
  simp only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename]
  exact .conjI (.impI (.impE (add (.conjR strip) _) (.conjR (.impE (add (.conjR right) _) (.impE (add (.conjL left) _)
    (.conjI (add (up inside) _) (.hyp (Or.inl rfl)))))))) (.impI (.conjR (.impE (add (.conjR left) _)
      (.impE (add (.conjL right) _) (.conjI (add (up ub) _) (.impE (add (.conjL strip) _) (.hyp (Or.inl rfl))))))))

/-- Replay the initial ν matrix at the actual compacted site: the valid-law
    index and ν are prefixed before projecting; the child and condition follow. -/
theorem with_initial_matrix {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count second sc}
    {b T L R one two condition child witness index : Fin l}
    (seed : ForcingCollectionSeeds.AtSeed row Δ r b T L R one two condition child witness index)
    (zf : ZFContext.Evidence Δ) (test : Formula 1) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    {a lawTable nil pred copy lawG D childTable g : Fin l}
    (v : ForcingCollectionFamilyOpening.FamilyIndex Δ (r w) (r z) b a lawTable nil pred copy lawG index 3 pointEquation)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) b g D)
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) g))
    (validSize : Derives Δ (successor (r (row.gs 3)) v.next))
    (firstCell : Derives Δ (StructuralListSyntax.consCode (r w) witness v.table D))
    (childCell : Derives Δ (StructuralListSyntax.consCode (r w) child col.direct childTable))
    (condCell : Derives Δ (StructuralListSyntax.consCode (r w) condition childTable T))
    (K A S Q G old parent base : Fin l)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hj : Derives Δ (.mem (r j) (r f)))
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (ha : Derives Δ (.mem a (r w))) (wn : Derives Δ (.mem witness (r w)))
    (cn : Derives Δ (.mem child (r w))) (pn : Derives Δ (.mem condition (r w)))
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) a lawTable base)
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (len : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    {params compactChild srcParent srcChild parentName : Fin l}
    (compactPair : ForcingCollectionFields.Pair Δ (r w) child witness params compactChild K)
    (sourcePair : ForcingCollectionFields.Pair Δ (r w) child witness srcParent srcChild A)
    (parentCell : Derives Δ (StructuralListSyntax.consCode (r w) parentName params srcParent))
    (parentNat : Derives Δ (.mem parentName (r w))) (oneSucc : Derives Δ (successor one (r z)))
    (lawParams : LawParameters Δ (r w) (r count) a params lawTable)
    (source : Derives Δ (substituted (r w) A S (r (sc 2)) (r f) (r z) b (r first) Q))
    (positive : Derives Δ (implication test (r w) (r z) b G Q))
    {P : Formula l} (left : Derives Δ (.equal seed.queries.guardFree.direct base) → Derives Δ P) :
    Derives Δ (P.conj (implication test (r w) (r z) b G R)) := by
  have wide := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain)
  have nextNat {x y : Fin l} (nat : Derives Δ (.mem x (r w))) (inc : Derives Δ (successor y x)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw nat inc
  have narrowNat := nextNat (nextNat hc (.conjL chain)) (.conjL (.conjR chain))
  have wideNat := nextNat (nextNat (move row.countNat) (.conjL wide)) (.conjL (.conjR wide))
  have sc₂ := Derives.conjL (.conjR (.conjR chain))
  have sc₃ := Derives.conjR (.conjR (.conjR chain))
  have gs₂ := Derives.conjL (.conjR (.conjR wide))
  have gs₃ := Derives.conjR (.conjR (.conjR wide))
  have idx : BackgroundInterval Δ (r w) (r (sc 2)) v.next v.table base :=
    atLaw.prefixed hw narrowNat ha sc₂ v.succ_ v.indexNat v.baseNat v.cons
  have before : BackgroundInterval Δ (r w) (r (sc 3)) (r (row.gs 3)) D base :=
    idx.prefixed hw (nextNat narrowNat sc₂) (nextNat ha v.succ_) sc₃ validSize wn
      (StructuralConsCore.range zf _ _ _ _ hw v.cons) firstCell
  have compact : BackgroundInterval Δ (r w) (r (sc 1)) (r (row.gs 1)) col.direct base :=
    before.second_site (sc := r ∘ sc) (gs := r ∘ row.gs) col site hw hc (move row.countNat) arity
      (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.parameters)) chain wide
  have dt := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  have childRow : BackgroundInterval Δ (r w) (r (sc 2)) (r (row.gs 2)) childTable base :=
    compact.prefixed hw narrowNat wideNat sc₂ gs₂ cn (.conjL (.conjL (.conjR (.conjR dt)))) childCell
  have finalRow : BackgroundInterval Δ (r w) (r (sc 3)) (r (row.gs 3)) T base :=
    childRow.prefixed hw (nextNat narrowNat sc₂) (nextNat wideNat gs₂) sc₃ gs₃ pn
      (StructuralConsCore.range zf _ _ _ _ hw childCell) condCell
  have typed := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ ground
  have same := finalRow.projected_table zf (row.guard.map r move) seed.queries.guardFree hw arity
    (.conjR (.conjL (.conjR (.conjR typed))))
  have h1 := SyntaxNumeralSyntax.intro_succ 0 one (r z) hz oneSucc
  have k₀ := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw wn compactPair.headNat compactPair.second hz
  have k₁ := Derives.impE (.conjR (StructuralListFieldCons.successor_iff zf _ _ _ _ _ _ child hw wn compactPair.headNat
    (OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic zf).base.extensionality hw hz) oneSucc compactPair.second))
    (StructuralListFieldCons.zero_value zf _ _ _ _ _ hw cn compactPair.tailNat compactPair.first hz)
  have sites : ForcingCollectionAssignment.SiteRestrictions Δ (r w) (r count) K A seed.queries.names.direct (r ∘ sc) := by
    intro d Θ s g₁ g₂ zf₁ lift left right
    let e := s ∘ r
    have wt := of_eq (omega_rename _ s) (lift hw)
    have comp := compactPair.map s lift
    have src := sourcePair.map s lift
    refine ⟨ForcingCollectionFields.collection zf₁ false _ _ g₁ _ _ _ _ _ _ _ (e ∘ sc) _ _ _ _
      wt (lift parentNat) (lift cn) (lift cn) (lift wn) src.tailNat comp src
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (lift parentCell)) src.first left, ?_⟩
    have fieldAt {t i x : Fin l} (h : Derives Δ (StructuralListFieldSyntax.field (r w) t i x)) :=
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift h)
    refine reads_second_site zf₁ (e ∘ sc) wt (of_eq (empty_rename _ s) (lift hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift h1)) (lift hc)
      (of_eq (SchemaIndexSyntax.chain_rename _ _ s) (lift chain)) right
      (fieldAt k₀) (fieldAt (.conjL seed.matrixFields)) (fieldAt k₁) (fieldAt (.conjR seed.matrixFields)) ?_
    intro k Ξ t i y ps zf₂ carry inside pos
    let a' := t ∘ s
    let μ := a' ∘ r
    have keep {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (carry (lift h))
    have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r a') (keep (move h))
    have ω' := of_eq (omega_rename _ a') (keep hw)
    have n := StructuralListTraceOrder.member_member zf₂ _ _ _ ω' (keep hc) inside
    have n₀ := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₂).base.extensionality ω' n (.conjL pos)
    have strip {h b c : Fin l} {u U : Fin k} (hn : Derives Δ (.mem h (r w))) (bn : Derives Δ (.mem b (r w)))
        (un : Derives Ξ (.mem u (μ w))) (inc : Derives Ξ (successor U u))
        (cell : Derives Δ (StructuralListSyntax.consCode (r w) h b c)) :=
      StructuralListFieldCons.successor_iff zf₂ _ _ _ _ _ _ y ω' (keep hn) (keep bn) un inc
        (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ a') (keep cell))
    have front := SyntaxTypeLocalTransfer.iff_trans (strip wn compactPair.headNat n₀ (.conjL (.conjR pos)) compactPair.second)
      (strip cn compactPair.tailNat n (.conjL pos) compactPair.first)
    have saved := (lawParams a' i (ps 0) (ps 1) y zf₂ keep inside (.conjL pos) (.conjL (.conjR pos))).2
    have cell {x u b : Fin l} (c : Derives Δ (StructuralListSyntax.consCode (r w) x u b)) :=
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ a') (keep c)
    have actual := initial_parameter_field (value := y) (seed.queries.map a' keep) zf₂ pass ps (keep v.indexNat) (keep v.baseNat)
      (cell v.cons) (col.map a' keep) (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ a') (keep site))
      (cell firstCell) (cell childCell) (cell condCell) ω' (of_eq (empty_rename _ a') (keep hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ a') (keep arity)) (keep hc) (keep wn) (keep cn) (keep pn)
      (of_eq (SchemaIndexSyntax.chain_rename _ _ a') (keep chain)) inside pos
    exact SyntaxTypeLocalTransfer.iff_trans front (SyntaxTypeLocalTransfer.iff_trans saved (.conjI (.conjR actual) (.conjL actual)))
  exact .conjI (left same) (seed.prove_matrix_at_projection zf test move compare K A S Q G len old parent base hw hz hj same ground runtime sites source positive)

/-- The positive matrix at the compacted ν site. -/
theorem prove_initial_matrix {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count second sc}
    {b T L R one two condition child witness index : Fin l}
    (seed : ForcingCollectionSeeds.AtSeed row Δ r b T L R one two condition child witness index)
    (zf : ZFContext.Evidence Δ) (test : Formula 1) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    {a lawTable nil pred copy lawG D childTable g : Fin l}
    (v : ForcingCollectionFamilyOpening.FamilyIndex Δ (r w) (r z) b a lawTable nil pred copy lawG index 3 pointEquation)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) b g D)
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) g))
    (validSize : Derives Δ (successor (r (row.gs 3)) v.next))
    (firstCell : Derives Δ (StructuralListSyntax.consCode (r w) witness v.table D))
    (childCell : Derives Δ (StructuralListSyntax.consCode (r w) child col.direct childTable))
    (condCell : Derives Δ (StructuralListSyntax.consCode (r w) condition childTable T))
    (K A S Q G old parent base : Fin l)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hj : Derives Δ (.mem (r j) (r f)))
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (ha : Derives Δ (.mem a (r w))) (wn : Derives Δ (.mem witness (r w)))
    (cn : Derives Δ (.mem child (r w))) (pn : Derives Δ (.mem condition (r w)))
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) a lawTable base)
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (len : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    {params compactChild srcParent srcChild parentName : Fin l}
    (compactPair : ForcingCollectionFields.Pair Δ (r w) child witness params compactChild K)
    (sourcePair : ForcingCollectionFields.Pair Δ (r w) child witness srcParent srcChild A)
    (parentCell : Derives Δ (StructuralListSyntax.consCode (r w) parentName params srcParent))
    (parentNat : Derives Δ (.mem parentName (r w))) (oneSucc : Derives Δ (successor one (r z)))
    (lawParams : LawParameters Δ (r w) (r count) a params lawTable)
    (source : Derives Δ (substituted (r w) A S (r (sc 2)) (r f) (r z) b (r first) Q))
    (positive : Derives Δ (implication test (r w) (r z) b G Q)) :
    Derives Δ (implication test (r w) (r z) b G R) :=
  .conjR (with_initial_matrix seed zf test move compare v col site validSize firstCell childCell condCell
    K A S Q G old parent base hw hz arity hj hc chain ha wn cn pn atLaw ground runtime len compactPair sourcePair
    parentCell parentNat oneSucc lawParams source positive (fun eq => eq))

private theorem route_from_equal_table {m} {Γ : Context m} {w S T U : Fin m} {src dst : Nat}
    (same : Derives Γ (.equal T U)) (route : Derives Γ (ForcingAtomicMonoImages.route src dst w U S)) :
    Derives Γ (ForcingAtomicMonoImages.route src dst w T S) := by
  let P := ForcingAtomicMonoImages.route src dst w.castSucc (Fin.last m) S.castSucc
  have atTerm (v : Fin m) : P.instantiate v = ForcingAtomicMonoImages.route src dst w v S := by
    simp only [P, Formula.instantiate, ForcingAtomicMonoImages.route_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atTerm T) (.eqSubst P (eq_symm same) (of_eq (atTerm U).symm route))

/-- The three concrete shifts permit comparison to the suffix of the actual
    returned wide table, including indices outside the forty shared entries. -/
structure ReturnedBackground {m} (Γ : Context m) (w z size b B C K i j u v x y source target : Fin m) where
  afterEta : Fin m
  afterChild : Fin m
  eta : BackgroundShift Γ w z size b B i j source afterEta
  child : BackgroundShift Γ w z size B C u v afterEta afterChild
  condition : BackgroundShift Γ w z size C K x y afterChild target

/-- The actual mixed-image tables for the three family openings, from the
fixed entry's names and parameters to the returned geometry query. -/
structure FamilyTablePath {m} (Γ : Context m) (w z j a b B C D T S names params : Fin m) where
  eta : Fin 10 → Fin m
  child : Fin 10 → Fin m
  condition : Fin 10 → Fin m
  atEta : Derives Γ (ForcingWeakenedImages.data w a j z b B T S eta)
  atChild : Derives Γ (ForcingWeakenedImages.data w a j z B C (eta 8) (eta 9) child)
  atCondition : Derives Γ (ForcingWeakenedImages.data w a j z C D (child 8) (child 9) condition)
  boundTable : condition 8 = names
  freeTable : condition 9 = params

def FamilyTablePath.matches {m} {Γ : Context m} {w z j a b B C D T S names params : Fin m}
    (path : FamilyTablePath Γ w z j a b B C D T S names params) (ib jf ub uf vb vf : Fin m) : Prop :=
  path.eta 2 = ib ∧ path.eta 3 = jf ∧ path.child 2 = ub ∧ path.child 3 = uf ∧ path.condition 2 = vb ∧ path.condition 3 = vf

theorem IndexQuery.with_returned_tables {bs fs : PureSyntaxQuotation.Ctx} {F : PureSyntaxQuotation.Fm bs fs} {m n} {Γ : Context m} {w z j b a T S G size K : Fin m}
    {n₀ n₁ A B R raw body : Fin m} (cover : IndexQuery Γ F w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (η : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n₀ n₁ b A B raw body R G)
    {leaves : ForcingCollectionSeeds.LeafEvidence n} {r₀ : Fin n → Fin m} {n₂ n₃ n₄ U V code Q : Fin m}
    (v : ForcingCollectionFamilyOpening.ReturnedSeed Γ leaves r₀ w z n₂ n₃ n₄ η.scope U V code Q η.guard.localGuard)
    (bg : OrbitBackground Γ w z size j K b S) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (terms params : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ F (r w) (r z) (r j) (r v.condition.scope) (r a) terms params (r v.condition.guard.localGuard) →
      ∀ finalBg : OrbitBackground Δ (r w) (r z) (r size) (r j) (r K) (r v.condition.scope) params,
      ReturnedBackground Δ (r w) (r z) (r size) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
        (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
        (r (v.condition.images 2)) (r (v.condition.images 3)) (r bg.base) finalBg.base →
      (∀ i original finalY, Derives Δ (.mem i (r a)) → Derives Δ (StructuralListFieldSyntax.field (r w) (r T) i original) →
        Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) (r b) (r η.scope)
        (r v.child.scope) (r v.condition.scope) (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2))
        (r (v.child.images 3)) (r (v.condition.images 2)) (r (v.condition.images 3)) original finalY) →
        Derives Δ (StructuralListFieldSyntax.field (r w) terms i finalY)) →
      (∀ i x, Derives Δ (.mem i (r w)) → Derives Δ (.mem i (r a)) → Derives Δ (StructuralListFieldSyntax.field (r w) (r T) i x) →
        Derives Δ (returnedOperand (r w) (r z) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
          (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
          (r (v.condition.images 2)) (r (v.condition.images 3)) terms i x)) →
      ∀ path : FamilyTablePath Δ (r w) (r z) (r j) (r a) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
        (r T) (r S) terms params, path.matches (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
          (r (v.condition.images 2)) (r (v.condition.images 3)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine OrbitCover.with_opening_background cover zf η bg hf hj out ?_
  intro l Δ r u ub zf₁ move u2 u3 first cov₁ bg₁ base₁ ub2 ub3 shift₁
  refine OrbitCover.with_opening_background cov₁ zf₁ (v.child.map r move) bg₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) (out.rename r) ?_
  intro k Θ s c cb zf₂ lift c2 c3 second cov₂ bg₂ base₂ cb2 cb3 shift₂
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine OrbitCover.with_opening_background cov₂ zf₂ (v.condition.map e pass) bg₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) (out.rename e) ?_
  intro l₃ Ω t p pb zf₃ step p2 p3 third cov₃ bg₃ base₃ pb2 pb3 shift₃
  let f := t ∘ e
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  have after {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (step (lift h))
  apply of_eq (rename_comp out e t).symm
  let changes : ReturnedBackground Ω (f w) (f z) (f size) (f b) (f η.scope) (f v.child.scope) (f v.condition.scope)
      (f (η.images 2)) (f (η.images 3)) (f (v.child.images 2)) (f (v.child.images 3))
      (f (v.condition.images 2)) (f (v.condition.images 3)) (f bg.base) bg₃.base :=
    ⟨t (s bg₁.base), t bg₂.base,
      ⟨f a, f T, t ∘ s ∘ ub, congrArg (t ∘ s) (ub2.trans u2), congrArg (t ∘ s) (ub3.trans u3),
        congrArg (t ∘ s) base₁.symm, of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ (t ∘ s)) (after shift₁)⟩,
      ⟨f a, t (s (u 8)), t ∘ cb, congrArg t (cb2.trans c2), congrArg t (cb3.trans c3), congrArg t base₂.symm,
        of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (step shift₂)⟩,
      ⟨f a, t (c 8), pb, pb2.trans p2, pb3.trans p3, base₃.symm, shift₃⟩⟩
  have firstAt := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ (t ∘ s)) (after first)
  have secondAt := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (step second)
  refine use f (p 8) (p 9) zf₃ send cov₃ bg₃ changes ?_ ?_ ⟨t ∘ s ∘ u, t ∘ c, p, firstAt, secondAt, third, rfl, rfl⟩ ?_
  · intro i original finalY inRange sourceY trace_
    apply field_through_family zf₃ (η := t ∘ s ∘ u) (child := t ∘ c) (p := p) firstAt secondAt third inRange inRange inRange sourceY
    simpa only [Function.comp_apply, u2, u3, c2, c3, p2, p3, ForcingCollectionFamilyOpening.PositiveOpening.map, f, e] using trace_
  · intro i original iw inside source
    have value := operand_through_family zf₃ (η := t ∘ s ∘ u) (child := t ∘ c) (p := p) firstAt secondAt third iw inside inside inside source
    simpa only [Function.comp_apply, u2, u3, c2, c3, p2, p3, ForcingCollectionFamilyOpening.PositiveOpening.map, f, e] using value
  · exact ⟨congrArg (t ∘ s) u2, congrArg (t ∘ s) u3, congrArg t c2, congrArg t c3, p2, p3⟩

/-- Carry I's orbit to the guard where the ground family has returned η, a child,
    and a condition. A traced Y from the membership atom is read on the transported orbit table. -/
theorem IndexQuery.with_returned_openings {bs fs : PureSyntaxQuotation.Ctx} {F : PureSyntaxQuotation.Fm bs fs} {m n} {Γ : Context m} {w z j b a T S G size K : Fin m}
    {n₀ n₁ A B R raw body : Fin m} (cover : IndexQuery Γ F w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (η : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n₀ n₁ b A B raw body R G)
    {leaves : ForcingCollectionSeeds.LeafEvidence n} {r₀ : Fin n → Fin m} {n₂ n₃ n₄ U V code Q : Fin m}
    (v : ForcingCollectionFamilyOpening.ReturnedSeed Γ leaves r₀ w z n₂ n₃ n₄ η.scope U V code Q η.guard.localGuard)
    (bg : OrbitBackground Γ w z size j K b S) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (terms params : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ F (r w) (r z) (r j) (r v.condition.scope) (r a) terms params (r v.condition.guard.localGuard) →
      ∀ finalBg : OrbitBackground Δ (r w) (r z) (r size) (r j) (r K) (r v.condition.scope) params,
      ReturnedBackground Δ (r w) (r z) (r size) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
        (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
        (r (v.condition.images 2)) (r (v.condition.images 3)) (r bg.base) finalBg.base →
      (∀ i original finalY, Derives Δ (.mem i (r a)) → Derives Δ (StructuralListFieldSyntax.field (r w) (r T) i original) →
        Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) (r b) (r η.scope)
        (r v.child.scope) (r v.condition.scope) (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2))
        (r (v.child.images 3)) (r (v.condition.images 2)) (r (v.condition.images 3)) original finalY) →
        Derives Δ (StructuralListFieldSyntax.field (r w) terms i finalY)) →
      (∀ i x, Derives Δ (.mem i (r w)) → Derives Δ (.mem i (r a)) → Derives Δ (StructuralListFieldSyntax.field (r w) (r T) i x) →
        Derives Δ (returnedOperand (r w) (r z) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
          (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
          (r (v.condition.images 2)) (r (v.condition.images 3)) terms i x)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine cover.with_returned_tables zf η v bg hf hj out ?_
  intro l Δ r terms params zf₁ move query background changes read find _ _
  exact use r terms params zf₁ move query background changes read find

theorem OrbitCover.with_returned_openings {m n} {Γ : Context m} {w z j b a T S G i Y size K : Fin m}
    {n₀ n₁ A B R raw body : Fin m} (cover : OrbitCover Γ w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (η : ForcingCollectionFamilyOpening.PositiveOpening Γ w z n₀ n₁ b A B raw body R G)
    {leaves : ForcingCollectionSeeds.LeafEvidence n} {r₀ : Fin n → Fin m} {n₂ n₃ n₄ U V code Q : Fin m}
    (v : ForcingCollectionFamilyOpening.ReturnedSeed Γ leaves r₀ w z n₂ n₃ n₄ η.scope U V code Q η.guard.localGuard)
    (bg : OrbitBackground Γ w z size j K b S) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (inRange : Derives Γ (.mem i a)) (sourceY : Derives Γ (StructuralListFieldSyntax.field w T i Y))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (terms params : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      OrbitCover Δ (r w) (r z) (r j) (r v.condition.scope) (r a) terms params (r v.condition.guard.localGuard) →
      ∀ finalBg : OrbitBackground Δ (r w) (r z) (r size) (r j) (r K) (r v.condition.scope) params,
      ReturnedBackground Δ (r w) (r z) (r size) (r b) (r η.scope) (r v.child.scope) (r v.condition.scope)
        (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2)) (r (v.child.images 3))
        (r (v.condition.images 2)) (r (v.condition.images 3)) (r bg.base) finalBg.base →
      (∀ finalY, Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) (r b) (r η.scope)
        (r v.child.scope) (r v.condition.scope) (r (η.images 2)) (r (η.images 3)) (r (v.child.images 2))
        (r (v.child.images 3)) (r (v.condition.images 2)) (r (v.condition.images 3)) (r Y) finalY) →
        Derives Δ (StructuralListFieldSyntax.field (r w) terms (r i) finalY)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine IndexQuery.with_returned_openings cover zf η v bg hf hj out ?_
  intro l Δ r terms params zf₁ move coverAt bgAt changes read _
  exact use r terms params zf₁ move coverAt bgAt changes (read (r i) (r Y) · (move inRange)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move sourceY)))

def allBody {bs fs : PureSyntaxQuotation.Ctx} (F : PureSyntaxQuotation.Fm bs fs) :
    PureSyntaxQuotation.Fm (.set :: bs) fs :=
  match F with
  | .forallE .set p => p
  | _ => .falsum

def impSide {bs fs : PureSyntaxQuotation.Ctx} (F : PureSyntaxQuotation.Fm bs fs) (right : Bool) :
    PureSyntaxQuotation.Fm bs fs :=
  match F with
  | .imp p q => if right then q else p
  | _ => .falsum

def familyTest := impSide (allBody (orbitSide true)) false
private def familyComponentFor (H : Formula 41) (right : Bool) : PureSyntaxQuotation.Fm (fo_bound_context 3) (fo_bound_context 41) :=
  match impSide (allBody (boundSide (ForcingCollectionFamilyBound.nameFamilyBodyFor H) true)) false with
  | .conj member domain => if right then domain else member
  | _ => .falsum

private abbrev familyComponent := familyComponentFor ForcingTargetTheory.constructibleNameDomain

private theorem witness_domain_at_zero (H : Formula 41) :
    Syntax.formula (Syntax.lift (Syntax.lift (Syntax.lift (bound := []) (fun i : Fin 41 =>
        .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i)))))
      (H.rename (Fin.lastCases (Fin.last 43) (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc))) =
      ForcingAtomicMonoImages.boundDomainQuote H (0 : Fin 3) (fun i => i.castSucc) := by
  rw [Syntax.rename, ForcingAtomicMonoImages.boundDomainQuote]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Syntax.lift] <;> rfl

private theorem family_domain_at_zero (H : Formula 41) :
    familyComponentFor H true = ForcingAtomicMonoImages.boundDomainQuote H (0 : Fin 3) (fun i => i.castSucc) :=
  witness_domain_at_zero H

private theorem orbit_domain_at_zero :
    familyComponent true = ForcingAtomicMonoImages.boundDomainQuote ForcingTargetTheory.constructibleNameDomain
      (0 : Fin 3) (fun i => i.castSucc) :=
  family_domain_at_zero ForcingTargetTheory.constructibleNameDomain

def orbitConditions := impSide (allBody (orbitSide true)) true
private def carrierTestFor (H : Formula 41) :=
  impSide (allBody (impSide (allBody (boundSide (ForcingCollectionFamilyBound.nameFamilyBodyFor H) true)) true)) false

def carrierTest := carrierTestFor ForcingTargetTheory.constructibleNameDomain
def edgeAndMember := impSide (allBody orbitConditions) true

/-- Both sides of the orbit clause are read on the actual term added to the
table. Its conclusion is available under G once the antecedent is established. -/
structure OrbitClause {bs fs : PureSyntaxQuotation.Ctx} (A B : PureSyntaxQuotation.Fm bs fs)
    {m} (Γ : Context m) (w z j b a T S G term : Fin m) where
  next : Fin m
  table : Fin m
  rawA : Fin m
  rawB : Fin m
  ante : Fin m
  consequent : Fin m
  result : Fin m
  succ_ : Derives Γ (successor next a)
  cons : Derives Γ (StructuralListSyntax.consCode w term T table)
  sourceTableNat : Derives Γ (.mem T w)
  termNat : Derives Γ (.mem term w)
  left : Derives Γ (PureQuotationSyntax.formula A w rawA)
  right : Derives Γ (PureQuotationSyntax.formula B w rawB)
  parts : Derives Γ (ForcingFormulaDiagram.binaryData 2 w table S next j z b rawA rawB result ante consequent)
  root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result)

def OrbitClause.map {bs fs : PureSyntaxQuotation.Ctx} {A B : PureSyntaxQuotation.Fm bs fs}
    {m l} {Γ : Context m} {Δ : Context l} {w z j b a T S G term : Fin m}
    (c : OrbitClause A B Γ w z j b a T S G term) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OrbitClause A B Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) (r term) :=
  ⟨r c.next, r c.table, r c.rawA, r c.rawB, r c.ante, r c.consequent, r c.result,
    of_eq (successor_rename _ _ r) (move c.succ_), of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move c.cons),
    move c.sourceTableNat, move c.termNat, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.left),
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.right),
    of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move c.parts),
    of_eq (implication_rename _ _ _ _ _ _ r) (move c.root)⟩

theorem OrbitClause.apply_at {bs fs : PureSyntaxQuotation.Ctx} {A B : PureSyntaxQuotation.Fm bs fs}
    {m} {Γ : Context m} {w z j b a T S G term : Fin m} (c : OrbitClause A B Γ w z j b a T S G term)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (ante : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.consequent) :=
  ForcingDensityGuards.apply_under_background zf w z b G c.ante c.consequent c.result hw hz hG
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR c.parts)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR c.parts)))
    (.conjL c.parts) ante c.root

theorem with_orbit_clause {bs fs : PureSyntaxQuotation.Ctx} (A B : PureSyntaxQuotation.Fm (.set :: bs) fs)
    {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z j b a T S G raw result term : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b term))
    (quote : Derives Γ (PureQuotationSyntax.formula (.forallE .set (.imp A B)) w raw))
    (query : Derives Γ (substituted w T S a j z b raw result))
    (root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      OrbitClause A B Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) (r term) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_quoted_instance zf (.imp A B) hw hz hG ht quote query root out ?_
  intro l Δ r child next table value zf₁ move quoted succ_ cell actual positive
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₁ true A B _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ r) (move hw)) quoted actual (out.rename r) ?_
  intro k Ξ s x y X Y zf₂ up left right parts
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (up (move h))
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass
    ⟨s next, s table, x, y, X, Y, s value, of_eq (successor_rename _ _ s) (up succ_),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up cell),
      pass (.conjL (.conjL (.conjR (.conjR (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))))))),
      pass (SyntaxTerms.range zf _ _ _ _ hw ht), left, right, parts,
      of_eq (implication_rename _ _ _ _ _ _ s) (up positive)⟩)

/-- Instantiate a returned-geometry clause in source order while retaining
the actual `eta` and `child` cons cells above the same index table. -/
private theorem with_three_guarded_terms {bs fs : PureSyntaxQuotation.Ctx}
    (A B : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs)
    {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G raw result eta child p : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (he : Derives Γ (SyntaxTermSyntax.term w z b eta))
    (hc : Derives Γ (SyntaxTermSyntax.term w z b child)) (hp : Derives Γ (SyntaxTermSyntax.term w z b p))
    (quote : Derives Γ (PureQuotationSyntax.formula (.forallE .set (.forallE .set (.forallE .set (.imp A B)))) w raw))
    (query : Derives Γ (substituted w T S a j z b raw result))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ te tc : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r eta) (r T) te) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r child) te tc) →
      OrbitClause A B Δ (r w) (r z) (r j) (r b) a₂ tc (r S) (r G) (r p) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_quoted_instance zf (.forallE .set (.forallE .set (.imp A B))) hw hz hG he quote query positive out ?_
  intro l Δ r raw₁ a₁ te Q₁ zf₁ move quote₁ succ₁ cell₁ sub₁ pos₁
  refine with_quoted_instance zf₁ (.forallE .set (.imp A B)) (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move hG))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hc)) quote₁ sub₁ pos₁ (out.rename r) ?_
  intro k Ξ s raw₂ a₂ tc Q₂ zf₂ up quote₂ succ₂ cell₂ sub₂ pos₂
  let e := s ∘ r
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (up (move pr))
  apply of_eq (rename_comp out r s).symm
  refine with_orbit_clause A B zf₂ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass hG))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass hp)) quote₂ sub₂ pos₂ (out.rename e) ?_
  intro n Θ t zf₃ step clause
  let u := t ∘ e
  have keep {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P e t) (step (pass pr))
  exact of_eq (rename_comp out e t).symm (use u (t (s a₁)) (t a₂) (t (s te)) (t tc) zf₃ keep
    (of_eq (successor_rename _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (step (up succ₁))))
    (of_eq (successor_rename _ _ t) (step succ₂))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (step (up cell₁))))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step cell₂)) clause)

/-- Read both geometry results from the actual implication's consequent
after discharging its exact antecedent under the same guard. -/
private theorem with_positive_pair {bs fs : PureSyntaxQuotation.Ctx}
    {m} {Γ : Context m} {w z j b a T S G raw result : Fin m}
    {L R : PureSyntaxQuotation.Fm bs fs}
    (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (.conj L R) w raw))
    (query : Derives Γ (substituted w T S a j z b raw result))
    (both : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (PureQuotationSyntax.formula L (r w) x) →
      Derives Δ (PureQuotationSyntax.formula R (r w) y) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (r T) (r S) (r a)
        (r j) (r z) (r b) x y (r result) X Y) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false L R _ _ _ _ _ _ _ _ _
    hw quote query out ?_
  intro l Δ r x y X Y zf₁ move left right parts
  have omega' := of_eq (omega_rename _ r) (move hw)
  have zero' := of_eq (empty_rename _ r) (move hz)
  have guard' := of_eq (formulaCode_rename _ _ _ _ r) (move hG)
  have tx := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR parts))
  have ty := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR parts))
  have tw := of_eq (formulaCode_rename _ _ _ _ r) (move (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query))
  have pos := of_eq (implication_rename _ _ _ _ _ _ r) (move both)
  have lx := ForcingRelationGuardProof.project zf₁ test false (r w) (r z) (r b) X Y (r result)
    omega' zero' tx ty tw (.conjL parts)
  have ry := ForcingRelationGuardProof.project zf₁ test true (r w) (r z) (r b) X Y (r result)
    omega' zero' tx ty tw (.conjL parts)
  exact use r x y X Y zf₁ move left right parts
    (ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ omega' zero' guard' tw tx pos lx)
    (ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ omega' zero' guard' tw ty pos ry)

private theorem OrbitClause.with_guarded_pair {bs fs : PureSyntaxQuotation.Ctx}
    {m} {Γ : Context m} {w z j b a T S G p : Fin m}
    {A L R : PureSyntaxQuotation.Fm bs fs}
    (c : OrbitClause A (.conj L R) Γ w z j b a T S G p) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (admitted : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (PureQuotationSyntax.formula L (r w) x) →
      Derives Δ (PureQuotationSyntax.formula R (r w) y) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (r c.table) (r S) (r c.next)
        (r j) (r z) (r b) x y (r c.consequent) X Y) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  exact with_positive_pair zf hw hz hG c.right (.conjR (.conjR c.parts)) (c.apply_at zf hw hz hG admitted) out use

def entryDensity := quotedMatrix ForcingCollectionEntry.denseIndexAtProduct
def entryAtName := allBody entryDensity
def entryAtCondition := allBody entryAtName
def entryInputs := impSide (allBody entryAtCondition) false
def entryWitnesses := impSide (allBody entryAtCondition) true

/-- The density query in the current free scope, with the actual table whose
first entry is the product. Its positive proof is relative to the same guard
as the forcing replay. -/
def exBody {bs fs : PureSyntaxQuotation.Ctx} (F : PureSyntaxQuotation.Fm bs fs) :
    PureSyntaxQuotation.Fm (.set :: bs) fs :=
  match F with
  | .existsE .set body => body
  | _ => .falsum

def andSide {bs fs : PureSyntaxQuotation.Ctx} (F : PureSyntaxQuotation.Fm bs fs) (right : Bool) :
    PureSyntaxQuotation.Fm bs fs :=
  match F with
  | .conj left rightSide => if right then rightSide else left
  | _ => .falsum

def entryInputForcedMember := andSide entryInputs false
private def entryInputConditions := andSide entryInputs true
def entryInputCarrier := andSide entryInputConditions false
def entryInputBelow := andSide entryInputConditions true

/-- The three internal positive proofs needed at the actual term table of the entry. -/
def EntryInputProofs {m} {Γ : Context m} {w z j b a T S G q : Fin m}
    (c : OrbitClause entryInputs entryWitnesses Γ w z j b a T S G q) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l)
      (rawA rawM rawO A M O : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula entryInputForcedMember (r w) rawA) →
      Derives Δ (PureQuotationSyntax.formula entryInputCarrier (r w) rawM) →
      Derives Δ (PureQuotationSyntax.formula entryInputBelow (r w) rawO) →
      Derives Δ (substituted (r w) (r c.table) (r S) (r c.next) (r j) (r z) (r b) rawA A) →
      Derives Δ (substituted (r w) (r c.table) (r S) (r c.next) (r j) (r z) (r b) rawM M) →
      Derives Δ (substituted (r w) (r c.table) (r S) (r c.next) (r j) (r z) (r b) rawO O) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) A) ∧
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) M) ∧
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) O)

/-- Assemble the actual density antecedent from the three checked leaf
queries at the unchanged runtime and guard. -/
theorem OrbitClause.admit_entry_inputs {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G q : Fin m} (c : OrbitClause entryInputs entryWitnesses Γ w z j b a T S G q)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (roots : EntryInputProofs c) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante) := by
  let test := OriginalAxiomCodeTest.test false
  let out := implication test w z b G c.ante
  have outer : entryInputs = .conj entryInputForcedMember entryInputConditions := rfl
  have inner : entryInputConditions = .conj entryInputCarrier entryInputBelow := rfl
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false entryInputForcedMember entryInputConditions
    _ _ _ _ _ _ _ _ _ hw (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w c.rawA) outer) c.left)
    (.conjL (.conjR c.parts)) out ?_
  intro l Δ r rawA rawPair A pair zf₁ move qA qPair outerData
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₁ false entryInputCarrier entryInputBelow
    _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (r w) rawPair) inner) qPair)
    (.conjR (.conjR outerData)) (out.rename r) ?_
  intro k Ξ t rawM rawO M O zf₂ lift qM qO innerData
  let e := t ∘ r
  have pass {F : Formula m} (proof : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r t) (lift (move proof))
  have atA := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift (.conjL (.conjR outerData)))
  have atPair := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift (.conjR (.conjR outerData)))
  have atM := Derives.conjL (.conjR innerData)
  have atO := Derives.conjR (.conjR innerData)
  obtain ⟨pA, pM, pO⟩ := roots e (t rawA) rawM rawO (t A) M O zf₂ pass
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift qA)) qM qO atA atM atO
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have gt := of_eq (formulaCode_rename _ _ _ _ e) (pass hG)
  have pPair := ForcingProofContext.join zf₂ test (e w) (e z) (e b) (e G) M O (t pair) wt zt gt
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atM)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atO) (.conjL innerData) pM pO
  apply of_eq (rename_comp out r t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact ForcingProofContext.join zf₂ test (e w) (e z) (e b) (e G) (t A) (t pair) (e c.ante) wt zt gt
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atA)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atPair)
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ t) (lift (.conjL outerData))) pA pPair

private def entryFactsAtTerms := exBody (exBody (exBody (exBody (exBody entryWitnesses))))
private def entryAtStronger := andSide (andSide (andSide entryFactsAtTerms true) true) true
private def fixedIndexWitness (body : Formula 42) :=
  let witnesses := impSide (allBody (allBody (allBody (quotedMatrix body)))) true
  let facts := exBody (exBody (exBody (exBody (exBody witnesses))))
  let stronger := andSide (andSide (andSide facts true) true) true
  exBody (andSide (impSide (allBody stronger) true) true)

def indexWitness := fixedIndexWitness ForcingCollectionEntry.denseIndexAtProduct
private def indexSeedClauses := andSide (andSide (andSide indexWitness true) true) true
private def entryVariables (k : Nat) : (n : Nat) → Fin (k+n) → Syntax.Tm (fo_bound_context n) (fo_bound_context k)
  | 0 => fun i => .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i)
  | n+1 => Syntax.lift (entryVariables k n)

def initialIndexLaw : PureSyntaxQuotation.Fm (fo_bound_context 11) (fo_bound_context 41) :=
  Syntax.formula (entryVariables 41 11) (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)
private def sourceAll {n} : Formula n → Formula (n+1)
  | .all q => q
  | _ => .bot

private def sourceExists {n} : Formula n → Formula (n+1)
  | .ex q => q
  | _ => .bot

private def sourceRight {n} : Formula n → Formula n
  | .imp _ q => q
  | _ => .bot

private def sourceSide {n} (right : Bool) : Formula n → Formula n
  | .conj p q => if right then q else p
  | _ => .bot

private theorem allBody_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) :
    allBody (Syntax.formula v F) = Syntax.formula (Syntax.lift v) (sourceAll F) := by cases F <;> rfl

private theorem exBody_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) :
    exBody (Syntax.formula v F) = Syntax.formula (Syntax.lift v) (sourceExists F) := by cases F <;> rfl

private theorem right_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) :
    impSide (Syntax.formula v F) true = Syntax.formula v (sourceRight F) := by cases F <;> rfl

private def sourceAnte {n} : Formula n → Formula n
  | .imp p _ => p
  | _ => .bot

private theorem ante_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) :
    impSide (Syntax.formula v F) false = Syntax.formula v (sourceAnte F) := by cases F <;> rfl

private theorem side_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) (right : Bool) :
    andSide (Syntax.formula v F) right = Syntax.formula v (sourceSide right F) := by cases F <;> cases right <;> rfl

private theorem initial_index_shape (order : Formula 42) (domain : Formula 41) (initial : Formula 52) :
    andSide (andSide (andSide (andSide (fixedIndexWitness (ForcingCollectionEntry.denseWithInitial order domain initial)) true) true) true) false =
      Syntax.formula (entryVariables 41 11) initial := by
  simp only [fixedIndexWitness, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote]
  apply congrArg (fun body => Syntax.formula (entryVariables 41 11) body)
  simp only [ForcingCollectionEntry.denseWithInitial, ForcingCollectionEntry.outputs, ForcingCollectionEntry.strongerIndex,
    sourceAll, sourceExists, sourceRight, sourceSide, Bool.false_eq_true, if_false, if_true, ↓reduceIte]

def indexGeometry := andSide indexSeedClauses true
private def returnedBody := allBody (allBody (allBody indexGeometry))
def indexGuard := impSide returnedBody false
def indexBelow := andSide (impSide returnedBody true) false
def indexEquality := andSide (impSide returnedBody true) true

def indexMember := andSide (andSide indexWitness true) false
def indexLaw := andSide (andSide (andSide indexWitness true) true) false

/-- A positive query on the table whose first term is the fixed entry index. -/


theorem IndexQuery.split {bs fs : PureSyntaxQuotation.Ctx} {m} {Γ : Context m}
    {L R : PureSyntaxQuotation.Fm bs fs} {w z j b a T S G}
    (q : IndexQuery Γ (.conj L R) w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ L (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ R (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_positive_pair zf hw hz hG q.quote q.query q.positive out ?_
  intro l Δ r x y X Y zf₁ move left right data_ px py
  exact use r zf₁ move ⟨x, X, left, .conjL (.conjR data_), px⟩ ⟨y, Y, right, .conjR (.conjR data_), py⟩

private abbrev productTraceMatrix := quotedMatrix ForcingSeparationConstructible.productTrace
def separationTrace := andSide productTraceMatrix false
private abbrev separationLayers := andSide productTraceMatrix true
def separationWitnessBound := andSide separationLayers false
def separationLayerRules := andSide separationLayers true

abbrev separationCover := quotedMatrix (ForcingSeparationConstructible.coversEntries 40 33 41)
abbrev separationParent := quotedMatrix ForcingSeparationConstructible.productParent
abbrev separationCoverWithParent : PureSyntaxQuotation.Fm [.set] (fo_bound_context 41) :=
  .conj separationCover separationParent

structure SeparationProductFacts {m} (Γ : Context m) (w z j b a T S G : Fin m) where
  inside : IndexQuery Γ (andSide (andSide productMatrix false) false) w z j b a T S G
  entries : IndexQuery Γ (quotedMatrix (ForcingSeparationConstructible.productEntries 33 40 41)) w z j b a T S G
  covers : IndexQuery Γ separationCoverWithParent w z j b a T S G
  trace : IndexQuery Γ separationTrace w z j b a T S G
  witnessBound : IndexQuery Γ separationWitnessBound w z j b a T S G
  layerRules : IndexQuery Γ separationLayerRules w z j b a T S G

private abbrev separationCoverage := allBody (allBody (allBody
  (quotedMatrix (ForcingSeparationConstructible.coversEntries 40 33 41))))
private abbrev coverageAfterEdge := impSide separationCoverage true
private abbrev coverageAfterCondition := impSide coverageAfterEdge true
abbrev separationProductMember := impSide coverageAfterCondition true

def separationProductPremise (i : Fin 3) :
    PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context 41) :=
  Fin.cases (impSide separationCoverage false)
    (fun j => Fin.cases (impSide coverageAfterEdge false) (fun _ => impSide coverageAfterCondition false) j) i

def productPremiseFormula (i : Fin 3) : Formula 3 :=
  Fin.cases (GraphSyntax.hasEdge 0 1)
    (fun j => Fin.cases (.mem 0 1) (fun _ => PairSyntax.ordered 0 1 2) j) i

private def productPremiseSlots (i : Fin 3) : Fin 3 → Fin 45 :=
  let child := (Fin.last 42).castSucc.castSucc
  let condition := (Fin.last 43).castSucc
  let pair := Fin.last 44
  let freeSlot := fun k : Fin 41 => k.castSucc.castSucc.castSucc.castSucc
  Fin.cases (fun j => Fin.cases (freeSlot 40) (SyntaxAtomSyntax.two child pair) j)
    (fun j => Fin.cases (fun k => Fin.cases condition (SyntaxAtomSyntax.two (freeSlot 33) pair) k)
      (fun _ k => Fin.cases pair (SyntaxAtomSyntax.two child condition) k) j) i

def separationProductPremiseRoles (i : Fin 3) : Fin 3 → Syntax.Tm (fo_bound_context 4) (fo_bound_context 41) :=
  let child : Syntax.Tm (fo_bound_context 4) (fo_bound_context 41) := .bvar (.there (.there .here))
  let condition : Syntax.Tm (fo_bound_context 4) (fo_bound_context 41) := .bvar (.there .here)
  let pair : Syntax.Tm (fo_bound_context 4) (fo_bound_context 41) := .bvar .here
  let freeSlot (k : Fin 41) : Syntax.Tm (fo_bound_context 4) (fo_bound_context 41) :=
    .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable k)
  Fin.cases (fun j => Fin.cases (freeSlot 40) (Source.SetLanguage.args2 child pair) j)
    (fun j => Fin.cases (fun k => Fin.cases condition (Source.SetLanguage.args2 (freeSlot 33) pair) k)
      (fun _ k => Fin.cases pair (Source.SetLanguage.args2 child condition) k) j) i

private theorem separation_product_role_eq (i : Fin 3) :
    entryVariables 41 4 ∘ productPremiseSlots i = separationProductPremiseRoles i := by
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => Fin.cases ?_ (fun n => n.elim0) v) k) i <;>
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => Fin.cases ?_ (fun n => n.elim0) v) k) j <;>
    simp only [Function.comp_apply, productPremiseSlots, separationProductPremiseRoles,
      Fin.cases_zero, Fin.cases_succ, SyntaxAtomSyntax.two, Source.SetLanguage.args2, entryVariables, Syntax.lift,
      Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

theorem separationProductPremise_quotation (i : Fin 3) :
    separationProductPremise i = Syntax.formula (separationProductPremiseRoles i) (productPremiseFormula i) := by
  have transport (j : Fin 3) (F : Formula 45)
      (same : F = (productPremiseFormula j).rename (productPremiseSlots j)) :
      Syntax.formula (entryVariables 41 4) F =
        Syntax.formula (separationProductPremiseRoles j) (productPremiseFormula j) :=
    (congrArg (fun body => Syntax.formula (entryVariables 41 4) body) same).trans
      ((Syntax.rename (entryVariables 41 4) (productPremiseSlots j) (productPremiseFormula j)).trans
        (congrArg (fun roles => Syntax.formula roles (productPremiseFormula j)) (separation_product_role_eq j)))
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => v.elim0) k) j) i <;>
    simp only [separationProductPremise, Fin.cases_zero, Fin.cases_succ, coverageAfterEdge,
      coverageAfterCondition, separationCoverage, quotedMatrix, allBody_quote, right_quote, ante_quote,
      ForcingSeparationConstructible.coversEntries, sourceAll, sourceRight, sourceAnte]
  case refine_1 =>
    apply transport (0 : Fin 3)
    simp only [productPremiseFormula, productPremiseSlots, Fin.cases_zero, GraphSyntax.hasEdge_rename] <;> rfl
  case refine_2 =>
    apply transport ((0 : Fin 2).succ)
    simp only [productPremiseFormula, productPremiseSlots, Fin.cases_zero, Fin.cases_succ, Source.Formula.rename] <;> rfl
  case refine_3 =>
    apply transport ((0 : Fin 1).succ.succ)
    simp only [productPremiseFormula, productPremiseSlots, Fin.cases_zero, Fin.cases_succ, PairSyntax.ordered_rename] <;> rfl

/-- Discharge the next antecedent on the very table used by the implication. -/
private theorem IndexQuery.with_consequent {bs fs : PureSyntaxQuotation.Ctx} {L R : PureSyntaxQuotation.Fm bs fs}
    {m} {Γ : Context m} {w z j b a T S G : Fin m}
    (q : IndexQuery Γ (.imp L R) w z j b a T S G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (out : Formula m)
    (premise : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x X : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula L (r w) x) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r j) (r z) (r b) x X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ R (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf true L R _ _ _ _ _ _ _ _ _ hw
    q.quote q.query out ?_
  intro l Δ r x y X Y zf₁ move left right parts
  have leftQuery := Derives.conjL (.conjR parts)
  have rightQuery := Derives.conjR (.conjR parts)
  have proof := ForcingDensityGuards.apply_under_background zf₁ (r w) (r z) (r b) (r G) X Y (r q.result)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ leftQuery)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ rightQuery) (.conjL parts)
    (premise r x X zf₁ move left leftQuery) (of_eq (implication_rename _ _ _ _ _ _ r) (move q.positive))
  exact use r zf₁ move ⟨y, Y, right, rightQuery, proof⟩

/-- Read membership of the same pair in the actual candidate product.
The three premises use the tables from the original universal instances. -/
theorem IndexQuery.with_separation_member_at_pair {m} {Γ : Context m}
    {w z j b a T S G child cond pair product sym : Fin m} (cover : IndexQuery Γ separationCover w z j b a T S G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b))
    (childTerm : Derives Γ (SyntaxTermSyntax.term w z b child))
    (condTerm : Derives Γ (SyntaxTermSyntax.term w z b cond))
    (pairTerm : Derives Γ (SyntaxTermSyntax.term w z b pair))
    (one : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (baseProduct : Derives Γ (StructuralListFieldSyntax.field w T z product))
    (out : Formula m)
    (premise : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A B C D E F : Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (successor B A) → Derives Δ (successor C B) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r child) (r T) D) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r cond) D E) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r pair) E F) →
      ∀ (i : Fin 3) (x X : Fin l), Derives Δ (PureQuotationSyntax.formula (separationProductPremise i) (r w) x) →
      Derives Δ (substituted (r w) F (r S) C (r j) (r z) (r b) x X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C F : Fin l), ZFContext.Evidence Δ →
      (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      ∀ member : IndexQuery Δ separationProductMember (r w) (r z) (r j) (r b) C F (r S) (r G),
      Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r sym) (r pair) (r product) member.result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_three_guarded_terms (separationProductPremise 0) coverageAfterEdge zf hw hz typed childTerm condTerm
    pairTerm cover.quote cover.query cover.positive out ?_
  intro l Δ r A B D E zf₁ move succA succB first second c
  let C := c.next
  let F := c.table
  have discharge : ∀ {k} {Θ : Context k} (s : Fin l → Fin k) (i : Fin 3) (x X : Fin k),
      ZFContext.Evidence Θ → (∀ {H}, Derives Δ H → Derives Θ (H.rename s)) →
      Derives Θ (PureQuotationSyntax.formula (separationProductPremise i) (s (r w)) x) →
      Derives Θ (substituted (s (r w)) (s F) (s (r S)) (s C) (s (r j)) (s (r z)) (s (r b)) x X) →
      Derives Θ (implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z)) (s (r b)) (s (r G)) X) := by
    intro k Θ s i x X zf₂ up quote query
    have keep {H : Formula m} (h : Derives Γ H) := of_eq (rename_comp H r s) (up (move h))
    exact premise (s ∘ r) (s A) (s B) (s C) (s D) (s E) (s F) zf₂ keep
      (of_eq (successor_rename _ _ s) (up succA)) (of_eq (successor_rename _ _ s) (up succB))
      (of_eq (successor_rename _ _ s) (up c.succ_))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up first))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up second))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up c.cons)) i x X quote query
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have gt := of_eq (formulaCode_rename _ _ _ _ r) (move typed)
  have edge := discharge id 0 _ _ zf₁ (fun h => of_eq (Reverse.source_rename_id _).symm h) c.left (.conjL (.conjR c.parts))
  let afterEdge : IndexQuery Δ (.imp (separationProductPremise 1) coverageAfterCondition)
      (r w) (r z) (r j) (r b) C F (r S) (r G) :=
    ⟨c.rawB, c.consequent, c.right, .conjR (.conjR c.parts), c.apply_at zf₁ wt zt gt edge⟩
  refine afterEdge.with_consequent zf₁ wt zt gt (out.rename r) (fun s x X hZ lift => discharge s 1 x X hZ lift) ?_
  intro k Θ s zf₂ step afterCondition
  let afterCondition' : IndexQuery Θ (.imp (separationProductPremise 2) separationProductMember)
      (s (r w)) (s (r z)) (s (r j)) (s (r b)) (s C) (s F) (s (r S)) (s (r G)) := afterCondition
  let e := s ∘ r
  have pass {H : Formula m} (pr : Derives Γ H) := of_eq (rename_comp H r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine afterCondition'.with_consequent zf₂ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (out.rename e) ?_ ?_
  · intro n Ξ t x X zf₃ lift
    exact discharge (t ∘ s) 2 x X zf₃ (fun h => of_eq (rename_comp _ s t) (lift (step h)))
  · intro n Ξ t zf₃ lift member
    let u := t ∘ s
    let ρ := u ∘ r
    have transport {H : Formula l} (h : Derives Δ H) := of_eq (rename_comp H s t) (lift (step h))
    have keep {H : Formula m} (h : Derives Γ H) := of_eq (rename_comp H r u) (transport (move h))
    have hw' := of_eq (omega_rename _ ρ) (keep hw)
    have hz' := of_eq (empty_rename _ ρ) (keep hz)
    have one' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (keep one)
    have nextA := of_eq (successor_rename _ _ u) (transport succA)
    have nextB := of_eq (successor_rename _ _ u) (transport succB)
    have two := SyntaxNumeralSyntax.intro_succ 1 _ _ one' nextA
    have three := SyntaxNumeralSyntax.intro_succ 2 _ _ two nextB
    have consAt {x y z : Fin l} (h : Derives Δ (StructuralListSyntax.consCode (r w) x y z)) :=
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ u) (transport h)
    have first' := consAt first
    have second' := consAt second
    have third' := consAt c.cons
    have baseAt := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (keep baseProduct)
    have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ cover.query)
    have baseNat : Derives Γ (.mem T w) := .conjL (.conjL (.conjR (.conjR (.conjL lists))))
    have childNat := SyntaxTerms.range zf₃ _ _ _ _ hw' (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (keep childTerm))
    have condNat := SyntaxTerms.range zf₃ _ _ _ _ hw' (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (keep condTerm))
    have pairNat := SyntaxTerms.range zf₃ _ _ _ _ hw' (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (keep pairTerm))
    have dNat := StructuralConsCore.range zf₃ _ _ _ _ hw' first'
    have eNat := transport c.sourceTableNat
    have inFirst := StructuralListFieldCons.successor_backward zf₃ _ _ _ _ _ _ _ hw' childNat (keep baseNat)
      (SyntaxNumerals.range zf₃ 0 _ _ hw' hz') (ForcingCompilerQuotation.numeral_successor zf₃ 0 _ _ hz' one')
      first' baseAt
    have inSecond := StructuralListFieldCons.successor_backward zf₃ _ _ _ _ _ _ _ hw' condNat dNat
      (SyntaxNumerals.range zf₃ 1 _ _ hw' one') nextA second' inFirst
    have inFinal := StructuralListFieldCons.successor_backward zf₃ _ _ _ _ _ _ _ hw' pairNat eNat
      (SyntaxNumerals.range zf₃ 2 _ _ hw' two) nextB third' inSecond
    have atPair := StructuralListFieldCons.zero_value zf₃ _ _ _ _ _ hw' pairNat eNat third' hz'
    have quoted : Derives Ξ (OriginalTreeQuotationSyntax.tree (ForcingCollectionPoint.boundMemberTree 3)
        (ρ w) member.raw) := member.quote
    have atom := ForcingCollectionPoint.quoted_bound_member_at zf₃ 3 hw' hz' three
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (keep symbol)) quoted member.query atPair inFinal
    exact of_eq (rename_comp out e t).symm
      (use (t ∘ e) (t (s C)) (t (s F)) zf₃ (fun h => of_eq (rename_comp _ e t) (lift (pass h))) member atom)

private abbrev separationProductMatrix : PureSyntaxQuotation.Fm [YesMetaZFC.SetTheory.SetSort.set]
    (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_context 41) := .conj (andSide productMatrix false)
  (.conj (quotedMatrix (ForcingSeparationConstructible.productEntries 33 40 41))
    (.conj separationCoverWithParent (quotedMatrix ForcingSeparationConstructible.productTrace)))

private theorem split_separation_product {m} {Γ : Context m} {w z j b a T S G : Fin m}
    (pair : IndexQuery Γ separationProductMatrix w z j b a T S G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      SeparationProductFacts Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine pair.split zf hw hz typed out ?_
  intro l Δ r zf₁ move spec cover
  let original : IndexQuery Δ (.conj (andSide (andSide productMatrix false) false)
      (andSide (andSide productMatrix false) true)) _ _ _ _ _ _ _ _ := spec
  refine original.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (out.rename r) ?_
  intro k Θ s zf₂ lift inside _
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine (cover.map s lift).split zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (out.rename e) ?_
  intro d Λ t zf₃ carry entries covered
  let u := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (carry (pass pr))
  apply of_eq (rename_comp out e t).symm
  refine covered.split zf₃ (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz))
    (of_eq (formulaCode_rename _ _ _ _ u) (keep typed)) (out.rename u) ?_
  intro h Ω v zf₄ push coverage traceLaw
  let toTrace := v ∘ u
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F u v) (push (keep pr))
  let trace : IndexQuery Ω (.conj separationTrace separationLayers) _ _ _ _ _ _ _ _ := traceLaw
  apply of_eq (rename_comp out u v).symm
  refine trace.split zf₄ (of_eq (omega_rename _ toTrace) (send hw)) (of_eq (empty_rename _ toTrace) (send hz))
    (of_eq (formulaCode_rename _ _ _ _ toTrace) (send typed)) (out.rename toTrace) ?_
  intro n Θ y zf₅ step comparison layers
  let toLayers := y ∘ toTrace
  have forward {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F toTrace y) (step (send pr))
  let layer : IndexQuery Θ (.conj separationWitnessBound separationLayerRules) _ _ _ _ _ _ _ _ := layers
  apply of_eq (rename_comp out toTrace y).symm
  refine layer.split zf₅ (of_eq (omega_rename _ toLayers) (forward hw)) (of_eq (empty_rename _ toLayers) (forward hz))
    (of_eq (formulaCode_rename _ _ _ _ toLayers) (forward typed)) (out.rename toLayers) ?_
  intro d Φ x zf₆ lift witnessBound rules
  exact of_eq (rename_comp out toLayers x).symm (use (x ∘ toLayers) zf₆
    (fun pr => of_eq (rename_comp _ toLayers x) (lift (forward pr)))
    ⟨(((inside.map t carry).map v push).map y step).map x lift,
      ((entries.map v push).map y step).map x lift, (coverage.map y step).map x lift,
      comparison.map x lift, witnessBound, rules⟩)

def separationProductWithGraph : Formula 42 :=
  ForcingSeparationConstructible.candidateProductBody.conj
    (ForcingSeparationConstructible.candidateGraphWitness.conj ForcingSeparationConstructible.candidateRankWitnesses)

abbrev separationGraph := quotedMatrix ForcingSeparationConstructible.candidateGraphWitness
abbrev separationRanks := quotedMatrix ForcingSeparationConstructible.candidateRankWitnesses
abbrev separationRankRule := quotedMatrix ForcingSeparationConstructible.candidateRankLayers

private abbrev separationRankSeed := allBody separationRankRule
abbrev separationRankContainsProduct := impSide separationRankSeed false
private abbrev separationRankAfterProduct := impSide separationRankSeed true
abbrev separationRankSeedInL := impSide separationRankAfterProduct false
abbrev separationRankWitnesses := impSide separationRankAfterProduct true

/-- Instantiate the rank rule at the actual seed term. The two seed premises
and the resulting rank existential use the same extension of the product table. -/
theorem IndexQuery.with_separation_rank_witnesses {m} {Γ : Context m}
    {w z j b a T S G seed : Fin m} (ranks : IndexQuery Γ separationRankRule w z j b a T S G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (seedTerm : Derives Γ (SyntaxTermSyntax.term w z b seed))
    (out : Formula m)
    (containsProduct : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A F x X : Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r seed) (r T) F) →
      Derives Δ (PureQuotationSyntax.formula separationRankContainsProduct (r w) x) →
      Derives Δ (substituted (r w) F (r S) A (r j) (r z) (r b) x X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X))
    (constructible : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A F x X : Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r seed) (r T) F) →
      Derives Δ (PureQuotationSyntax.formula separationRankSeedInL (r w) x) →
      Derives Δ (substituted (r w) F (r S) A (r j) (r z) (r b) x X) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) X))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A F : Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r seed) (r T) F) →
      IndexQuery Δ separationRankWitnesses (r w) (r z) (r j) (r b) A F (r S) (r G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_orbit_clause separationRankContainsProduct separationRankAfterProduct zf hw hz typed seedTerm
    ranks.quote ranks.query ranks.positive out ?_
  intro l Δ r zf₁ move opened
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have guard := of_eq (formulaCode_rename _ _ _ _ r) (move typed)
  have contains := containsProduct r opened.next opened.table opened.rawA opened.ante zf₁ move
    opened.succ_ opened.cons opened.left (.conjL (.conjR opened.parts))
  let afterProduct : IndexQuery Δ (.imp separationRankSeedInL separationRankWitnesses)
      (r w) (r z) (r j) (r b) opened.next opened.table (r S) (r G) :=
    ⟨opened.rawB, opened.consequent, opened.right, .conjR (.conjR opened.parts),
      opened.apply_at zf₁ wt zero guard contains⟩
  refine afterProduct.with_consequent zf₁ wt zero guard (out.rename r) ?_ ?_
  · intro k Θ s x X zf₂ up quote query
    let e := s ∘ r
    exact constructible e (s opened.next) (s opened.table) x X zf₂
      (fun pr => of_eq (rename_comp _ r s) (up (move pr)))
      (of_eq (successor_rename _ _ s) (up opened.succ_))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up opened.cons)) quote query
  · intro k Θ s zf₂ up witnesses
    exact of_eq (rename_comp out r s).symm
      (use (s ∘ r) (s opened.next) (s opened.table) zf₂
        (fun pr => of_eq (rename_comp _ r s) (up (move pr)))
        (of_eq (successor_rename _ _ s) (up opened.succ_))
        (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up opened.cons)) witnesses)

/-- Open the graph and rank rules and the product facts under the same filtered-name
guard, with the same raised bound and free tables. -/
structure FilteredProductFacts {m} (Γ : Context m) (w z j b a T S B guard : Fin m)
    (filterImages : Fin 10 → Fin m) where
  images : Fin 10 → Fin m
  bound_eq : images 2 = filterImages 2
  free_eq : images 3 = filterImages 3
  shifted : Derives Γ (ForcingWeakenedImages.data w a j z b B T S images)
  facts : SeparationProductFacts Γ w z j B a (images 8) (images 9) guard
  graph : IndexQuery Γ separationGraph w z j B a (images 8) (images 9) guard
  ranks : IndexQuery Γ separationRanks w z j B a (images 8) (images 9) guard

attribute [local irreducible] ForcingSeparationConstructible.candidateGraphWitness
  ForcingSeparationConstructible.candidateRankWitnesses in
theorem with_separation_product_facts {m} {Γ : Context m} {w z j b nil args raw Q G : Fin m}
    (p : ProductWitness Γ w z j b nil args raw Q G (quotedMatrix separationProductWithGraph))
    {arity next table params parent matrix result : Fin m}
    (o : ForcingCollectionFamilyOpening.PositiveOpening Γ w z arity next p.scope table params
      parent matrix result p.localGuard) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FilteredProductFacts Δ (r w) (r z) (r j) (r p.scope) (r p.one) (r (p.outputs 7)) (r (p.images 9))
        (r o.scope) (r o.guard.localGuard) (r ∘ o.images) → Derives Δ (out.rename r)) : Derives Γ out := by
  have opened := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.opened
  let q : IndexQuery Γ (.conj separationProductMatrix (.conj separationGraph separationRanks)) w z j p.scope p.one
      (p.outputs 7) (p.images 9) p.localGuard :=
    ⟨p.matrix, p.outputs 8, p.quoted, opened.query, p.propertyProof⟩
  refine q.with_opening zf o out ?_
  intro l Δ r im zf₁ move heB heF shifted raised
  have ω := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have guard := of_eq (formulaCode_rename _ _ _ _ r) (move o.guard.typed)
  refine raised.split zf₁ ω zero guard (out.rename r) ?_
  intro k Θ s zf₂ lift description rules
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  refine of_eq (rename_comp out r s).symm ?_
  refine rules.split zf₂ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass o.guard.typed))
    (out.rename e) ?_
  intro n Ξ t zf₃ keep graph ranks
  let ρ := t ∘ e
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (keep (pass pr))
  have shifted' := of_eq (rename_comp _ s t) (keep (lift shifted))
  refine of_eq (rename_comp out e t).symm ?_
  refine split_separation_product (description.map t keep) zf₃ (of_eq (omega_rename _ ρ) (send hw))
    (of_eq (empty_rename _ ρ) (send hz)) (of_eq (formulaCode_rename _ _ _ _ ρ) (send o.guard.typed))
    (out.rename ρ) ?_
  intro d Φ x zf₄ carry facts
  let u := x ∘ t ∘ s
  have actual := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ u)
    (of_eq (rename_comp _ (t ∘ s) x) (carry shifted'))
  exact of_eq (rename_comp out ρ x).symm
    (use (x ∘ ρ) zf₄ (fun pr => of_eq (rename_comp _ ρ x) (carry (send pr)))
      ⟨u ∘ im, congrArg u heB, congrArg u heF, actual, facts, graph.map x carry, ranks.map x carry⟩)

/-- Split the actual opened index witness once. Product membership, the seed
    guard equivalence, and the returned geometry use the very same index table. -/
theorem with_index_facts {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G : Fin m} (allFacts : IndexQuery Γ indexWitness w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ indexMember (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ indexLaw (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ initialIndexLaw (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ indexGeometry (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let facts : IndexQuery Γ (.conj (andSide indexWitness false) (andSide indexWitness true)) w z j b a T S G := allFacts
  refine facts.split zf hw hz hG out ?_
  intro l Δ r zf₁ move _ tail
  let more : IndexQuery Δ (.conj indexMember (andSide (andSide indexWitness true) true)) _ _ _ _ _ _ _ _ := tail
  refine more.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move hG)) (out.rename r) ?_
  intro n Θ s zf₂ lift member rest
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  let laws : IndexQuery Θ (.conj indexLaw indexSeedClauses) _ _ _ _ _ _ _ _ := rest
  apply of_eq (rename_comp out r s).symm
  refine laws.split zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG)) (out.rename e) ?_
  intro d Ξ t zf₃ step law clauses
  let f := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  let pair : IndexQuery Ξ (.conj (andSide indexSeedClauses false) indexGeometry) _ _ _ _ _ _ _ _ := clauses
  apply of_eq (rename_comp out e t).symm
  refine pair.split zf₃ (of_eq (omega_rename _ f) (keep hw)) (of_eq (empty_rename _ f) (keep hz))
    (of_eq (formulaCode_rename _ _ _ _ f) (keep hG)) (out.rename f) ?_
  intro k Λ u zf₄ up initial returned
  exact of_eq (rename_comp out f u).symm (use (u ∘ f) zf₄ (fun h => of_eq (rename_comp _ f u) (up (keep h)))
    ((member.map t step).map u up) (law.map u up)
    ⟨initial.raw, initial.result, of_eq (congrArg (fun F => PureQuotationSyntax.formula F _ initial.raw)
      (initial_index_shape ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain))) initial.quote,
      initial.query, initial.positive⟩ returned)

private def initialDomain : PureSyntaxQuotation.Fm (fo_bound_context 12) (fo_bound_context 41) :=
  impSide (allBody initialIndexLaw) false
def initialIndexGuard : PureSyntaxQuotation.Fm (fo_bound_context 12) (fo_bound_context 41) :=
  impSide (allBody initialIndexLaw) true



private theorem entryVariables_old {k} (n : Nat) (i : Fin k) :
    entryVariables k n (old n i) = .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, ih]; rfl



private theorem entry_head {n} {bound free : Syntax.Ctx} (vars : Fin n → Syntax.Tm bound free) :
    Syntax.lift vars (Fin.last n) = .bvar .here := by
  simp only [Syntax.lift, Fin.lastCases_last]

private theorem initial_domain_slot (H : Formula 41) :
    Syntax.formula (entryVariables 41 12) (H.rename (Fin.lastCases (Fin.last 52) (fun i : Fin 40 => old 12 i.castSucc))) =
      ForcingAtomicMonoImages.boundDomainQuote H (0 : Fin 12) (fun i => i.castSucc) := by
  rw [Syntax.rename, ForcingAtomicMonoImages.boundDomainQuote]
  apply congrArg (fun roles => Syntax.formula roles H)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    exact entry_head (entryVariables 41 11)
  · simp only [Fin.lastCases_castSucc, entryVariables_old]

private theorem initial_domain_at_zero :
    initialDomain = ForcingAtomicMonoImages.boundDomainQuote ForcingTargetTheory.constructibleNameDomain
      (0 : Fin 12) (fun i => i.castSucc) :=
  (show ∀ H : Formula 41, impSide (allBody (Syntax.formula (entryVariables 41 11)
      (ForcingCollectionEntry.initialIndexAt H))) false =
      ForcingAtomicMonoImages.boundDomainQuote H (0 : Fin 12) (fun i => i.castSucc) from
    fun H => initial_domain_slot H) ForcingTargetTheory.constructibleNameDomain

/-- Bound slots of the ground seed in the opened initial index law:
condition, child, witness, fixed index. -/
def initialBoundSlot : Fin 4 → Fin 12 :=
  Fin.cases 2 (Fin.cases 6 (Fin.cases 0 (fun _ => 1)))

def initialFreeSlot : Fin 42 → Fin 41 :=
  Fin.lastCases (Fin.last 40) (Fin.lastCases (33 : Fin 41) (fun i => i.castSucc))

private def seedSourceSlot : Fin 46 → Fin 53 :=
  Fin.lastCases (old 1 (Fin.last 51)) (Fin.lastCases (Fin.last 52)
    (Fin.lastCases (old 6 (Fin.last 46)) (Fin.lastCases (old 2 (Fin.last 50)) (fun i => old 12 (initialFreeSlot i)))))

private def initialGuardBody (H : Formula 41) : Formula 53 :=
  ForcingCollectionSeeds.guard H (fun i => old 12 i.castSucc) (old 12 (33 : Fin 41)) (old 12 (Fin.last 40))
    (old 2 (Fin.last 50)) (old 6 (Fin.last 46)) (Fin.last 52) (old 1 (Fin.last 51))

private theorem seed_at_initial_slots (H : Formula 41) :
    (ForcingCollectionSeeds.seedGuardBody H).rename seedSourceSlot = initialGuardBody H := by
  rw [ForcingCollectionSeeds.seedGuardBody, ForcingCollectionSeeds.guard_rename]
  have p : slot (m := 42) 4 0 = old 3 (Fin.last 42) := Fin.ext rfl
  have child : slot (m := 42) 4 1 = old 2 (Fin.last 43) := Fin.ext rfl
  have nu : slot (m := 42) 4 2 = old 1 (Fin.last 44) := Fin.ext rfl
  have idx : slot (m := 42) 4 3 = Fin.last 45 := Fin.ext rfl
  simp only [initialGuardBody, seedSourceSlot, initialFreeSlot, Function.comp_def, p, child, nu, idx, old,
    Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem initial_guard_projection (H : Formula 41) :
    impSide (allBody (Syntax.formula (entryVariables 41 11) (ForcingCollectionEntry.initialIndexAt H))) true =
      Syntax.formula (entryVariables 41 12) (initialGuardBody H) := rfl

private theorem routedBound_at {n : Nat} (slots : Fin 4 → Fin n) (i : Fin 4) (j : Fin n) (eq : slots i = j) :
    ForcingRelationSource.mapping (b := []) (f := fo_bound_context (41+n))
        (fun t => .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable
          ((slots t).castLE (Nat.le_add_left n 41))))
        (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i) =
      ForcingRelationSource.mapping (b := []) (f := fo_bound_context (41+n))
        (fun t : Fin n => .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (t.castLE (Nat.le_add_left n 41))))
        (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable j) := by
  rw [ForcingRelationSource.mapping_at, ForcingRelationSource.mapping_at, eq]

private theorem same_initial_guard (H : Formula 41) :
    ForcingAtomicMonoImages.routedQuote (fun i => (initialBoundSlot i).castLE (Nat.le_add_left 12 41))
      (fun i => (initialFreeSlot i).addNat 12) (ForcingCollectionSeeds.guardQuote H) =
    ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 12) (initialGuardBody H)) := by
  rw [← seed_at_initial_slots, Syntax.rename, ForcingCollectionSeeds.guardQuote,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingCollectionSeeds.seedGuardBody H))
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i) i) i
  all_goals simp only [seedSourceSlot, Fin.lastCases_last, Fin.lastCases_castSucc, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  case refine_1 => exact routedBound_at initialBoundSlot 3 1 (by decide)
  case refine_2 => exact routedBound_at initialBoundSlot 2 0 (by decide)
  case refine_3 => exact routedBound_at initialBoundSlot 1 6 (by decide)
  case refine_4 => exact routedBound_at initialBoundSlot 0 2 (by decide)

private def returnedBoundSlot (i : Fin 4) : Fin 14 := i.castLE (by decide)

private def returnedSourceSlot : Fin 46 → Fin 55 :=
  Fin.lastCases (old 3 (Fin.last 51)) (Fin.lastCases (old 2 (Fin.last 52))
    (Fin.lastCases (old 1 (Fin.last 53)) (Fin.lastCases (Fin.last 54) (fun i => old 14 (initialFreeSlot i)))))

private def returnedGuardBody (H : Formula 41) : Formula 55 :=
  ForcingCollectionSeeds.guard H (fun i => old 14 i.castSucc) (old 14 (33 : Fin 41)) (old 14 (Fin.last 40))
    (Fin.last 54) (old 1 (Fin.last 53)) (old 2 (Fin.last 52)) (old 3 (Fin.last 51))

private theorem seed_at_returned_slots (H : Formula 41) :
    (ForcingCollectionSeeds.seedGuardBody H).rename returnedSourceSlot = returnedGuardBody H := by
  rw [ForcingCollectionSeeds.seedGuardBody, ForcingCollectionSeeds.guard_rename]
  have p : slot (m := 42) 4 0 = old 3 (Fin.last 42) := Fin.ext rfl
  have child : slot (m := 42) 4 1 = old 2 (Fin.last 43) := Fin.ext rfl
  have eta : slot (m := 42) 4 2 = old 1 (Fin.last 44) := Fin.ext rfl
  have idx : slot (m := 42) 4 3 = Fin.last 45 := Fin.ext rfl
  simp only [returnedGuardBody, returnedSourceSlot, initialFreeSlot, Function.comp_def, p, child, eta, idx, old,
    Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem returned_guard_projection (order : Formula 42) (H : Formula 41) :
    let witness := fixedIndexWitness (ForcingCollectionEntry.denseWithInitial order H (ForcingCollectionEntry.initialIndexAt H))
    let geometry := andSide (andSide (andSide (andSide witness true) true) true) true
    impSide (allBody (allBody (allBody geometry))) false = Syntax.formula (entryVariables 41 14) (returnedGuardBody H) := by
  dsimp only
  simp only [fixedIndexWitness, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote, ante_quote]
  apply congrArg (fun F => Syntax.formula (entryVariables 41 14) F)
  simp only [ForcingCollectionEntry.denseWithInitial, ForcingCollectionEntry.outputs, ForcingCollectionEntry.strongerIndex,
    ForcingCollectionEntry.returnedGeometry, sourceAll, sourceExists, sourceRight, sourceSide, sourceAnte, ↓reduceIte]
  rfl

private theorem same_returned_guard (H : Formula 41) :
    ForcingAtomicMonoImages.routedQuote (fun i => (returnedBoundSlot i).castLE (Nat.le_add_left 14 41))
      (fun i => (initialFreeSlot i).addNat 14) (ForcingCollectionSeeds.guardQuote H) =
    ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 14) (returnedGuardBody H)) := by
  rw [← seed_at_returned_slots, Syntax.rename, ForcingCollectionSeeds.guardQuote,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingCollectionSeeds.seedGuardBody H))
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i) i) i
  all_goals simp only [returnedSourceSlot, Fin.lastCases_last, Fin.lastCases_castSucc, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  case refine_1 => exact routedBound_at returnedBoundSlot 3 3 (by decide)
  case refine_2 => exact routedBound_at returnedBoundSlot 2 2 (by decide)
  case refine_3 => exact routedBound_at returnedBoundSlot 1 1 (by decide)
  case refine_4 => exact routedBound_at returnedBoundSlot 0 0 (by decide)

private theorem returned_index_quote :
    ForcingAtomicMonoImages.routedQuote (fun i => (returnedBoundSlot i).castLE (Nat.le_add_left 14 41))
        (fun i => (initialFreeSlot i).addNat 14) (ForcingCollectionSeeds.guardQuote ForcingTargetTheory.constructibleNameDomain) =
      ForcingAtomicMonoImages.prefixQuote (n := 14) (k := 41) indexGuard :=
  (same_returned_guard ForcingTargetTheory.constructibleNameDomain).trans
    (congrArg ForcingAtomicMonoImages.prefixQuote
      (returned_guard_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain).symm)

private def returnedEqualityBody (R : Formula 42) : Formula 55 :=
  ForcingAtomicRelations.forces true R (fun i => old 14 i.castSucc) (old 14 (33 : Fin 41))
    (old 12 (Fin.last 42)) (old 1 (Fin.last 53)) (Fin.last 54)

private theorem returned_equality_projection (R : Formula 42) (H : Formula 41) :
    let witness := fixedIndexWitness (ForcingCollectionEntry.denseWithInitial R H (ForcingCollectionEntry.initialIndexAt H))
    let geometry := andSide (andSide (andSide (andSide witness true) true) true) true
    andSide (impSide (allBody (allBody (allBody geometry))) true) true =
      Syntax.formula (entryVariables 41 14) (returnedEqualityBody R) := by
  dsimp only
  simp only [fixedIndexWitness, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote]
  apply congrArg (fun F => Syntax.formula (entryVariables 41 14) F)
  simp only [ForcingCollectionEntry.denseWithInitial, ForcingCollectionEntry.outputs, ForcingCollectionEntry.strongerIndex,
    ForcingCollectionEntry.returnedGeometry, sourceAll, sourceExists, sourceRight, sourceSide, ↓reduceIte]
  rfl

private def equalityBoundSlot : Fin 2 → Fin 55 := Fin.cases 1 (fun _ => 12)
private def equalityFreeSlot : Fin 42 → Fin 55 := Fin.lastCases 0 (Fin.lastCases 47 (fun i : Fin 40 => i.castSucc.addNat 14))
private def equalitySourceSlot : Fin 44 → Fin 55 :=
  Fin.lastCases (old 1 (Fin.last 53)) (Fin.lastCases (old 12 (Fin.last 42))
    (Fin.lastCases (Fin.last 54) (Fin.lastCases (old 14 (33 : Fin 41)) (fun i => old 14 i.castSucc))))

private theorem returned_equality_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate true R).rename equalitySourceSlot = returnedEqualityBody R := by
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename, returnedEqualityBody,
    equalitySourceSlot, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem returned_equality_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote equalityBoundSlot equalityFreeSlot (ForcingAtomicCode.template true R) =
      ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 14) (returnedEqualityBody R)) := by
  rw [← returned_equality_slots, Syntax.rename, ForcingAtomicCode.template_as_source,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingAtomicCode.sourceTemplate true R))
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => Fin.lastCases ?_ (fun v => ?_) h) k) j) i
  all_goals simp only [equalitySourceSlot, equalityFreeSlot, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc, Fin.lastCases_last,
    entryVariables_old, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

private theorem returned_equality_template :
    ForcingAtomicMonoImages.routedQuote equalityBoundSlot equalityFreeSlot
      (ForcingAtomicCode.template true ForcingTargetTheory.constructibleOrder) =
      ForcingAtomicMonoImages.prefixQuote (n := 14) (k := 41) indexEquality :=
  (returned_equality_quote _).trans (congrArg ForcingAtomicMonoImages.prefixQuote
    (returned_equality_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain).symm)

/-- Compare the actual fixed-index guard code with a query of the ground seed. -/
private theorem initial_guard_query_eq {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b f size four next nil D S table free seedRaw L raw result : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hNil : Derives Γ (termList w z z b nil))
    (hFour : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hsize : Derives Γ (SyntaxNumeralSyntax.numeral 41 size))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 12 next))
    (bounds : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (initialBoundSlot i).val w D table))
    (frees : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (initialFreeSlot i).val w S free))
    (seed : Derives Γ (PureQuotationSyntax.formula (ForcingCollectionSeeds.guardQuote ForcingTargetTheory.constructibleNameDomain) w seedRaw))
    (leaf : Derives Γ (substituted w D S four f z b seedRaw L))
    (quote : Derives Γ (PureQuotationSyntax.formula initialIndexGuard w raw))
    (actual : Derives Γ (substituted w table free next size z b raw result)) : Derives Γ (.equal result L) := by
  let H := ForcingTargetTheory.constructibleNameDomain
  have syntaxEq := (same_initial_guard H).trans (congrArg ForcingAtomicMonoImages.prefixQuote (initial_guard_projection H).symm)
  exact ForcingAtomicMonoImages.compare_routed_queries zf initialBoundSlot initialFreeSlot
    (ForcingCollectionSeeds.guardQuote H) initialIndexGuard syntaxEq hw hz hNil hFour hf arity hsize bounds frees seed quote leaf actual

/-- Instantiate the fixed-index law at the actual initial witness. The only
logical input is its positive domain query on the canonical name table. -/
theorem at_initial_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G nu base size I whole graph args nil raw result : Fin m}
    (law : IndexQuery Γ initialIndexLaw w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 11 a)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b nu))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w base S))
    (values : Derives Γ (ForcingExistDomainImages.data 40 w size j z b base I nu whole graph args))
    (quoted : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w raw))
    (actual : Derives Γ (substituted w nil args z j z b raw result))
    (named : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ c : OrbitClause initialDomain initialIndexGuard Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) (r nu),
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) c.consequent) →
        Derives Δ (out.rename r)) : Derives Γ out := by
  have shape : initialIndexLaw = .forallE .set (.imp initialDomain initialIndexGuard) := rfl
  refine with_orbit_clause initialDomain initialIndexGuard zf hw hz hG ht (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w law.raw) shape) law.quote) law.query law.positive out ?_
  intro l Δ r zf₁ move c
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have scope := SyntaxNumeralSyntax.intro_succ 11 _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move ha)) c.succ_
  have atHead := StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ wt c.termNat c.sourceTableNat c.cons zt
  have same := ForcingAtomicMonoImages.bound_domain_matches_canonical zf₁ ForcingTargetTheory.constructibleNameDomain
    (0 : Fin 12) (fun i => i.castSucc) (fun _ => rfl) wt zt scope
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) zt atHead
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (background i)))
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move values))
    (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (r w) c.rawA) initial_domain_at_zero) c.left)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quoted)) (.conjL (.conjR c.parts))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move actual))
  exact use r zf₁ move c (c.apply_at zf₁ wt zt (of_eq (formulaCode_rename _ _ _ _ r) (move hG))
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same)
      (of_eq (implication_rename _ _ _ _ _ _ r) (move named))))

/-- Read the clause of the *same* stronger index in the source quotation, and
    specialize it at the returned η, child and condition in that order. -/
theorem at_index_geometry {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G eta child p : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (he : Derives Γ (SyntaxTermSyntax.term w z b eta)) (hc : Derives Γ (SyntaxTermSyntax.term w z b child))
    (hp : Derives Γ (SyntaxTermSyntax.term w z b p))
    (geometry : IndexQuery Γ indexGeometry w z j b a T S G)
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ te tc : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r eta) (r T) te) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r child) te tc) →
      OrbitClause indexGuard (.conj indexBelow indexEquality) Δ (r w) (r z) (r j) (r b) a₂ tc (r S) (r G) (r p) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have shape : indexGeometry = .forallE .set (.forallE .set (.forallE .set (.imp indexGuard (.conj indexBelow indexEquality)))) := rfl
  exact with_three_guarded_terms indexGuard (.conj indexBelow indexEquality) zf hw hz hG he hc hp (shape ▸ geometry.quote)
    geometry.query geometry.positive out use

structure ProductDensity {m} (Γ : Context m) (w z j b a T S G : Fin m) where
  raw : Fin m
  result : Fin m
  quote : Derives Γ (PureQuotationSyntax.formula entryDensity w raw)
  query : Derives Γ (substituted w T S a j z b raw result)
  positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result)

def ProductDensity.map {m l} {Γ : Context m} {Δ : Context l} {w z j b a T S G : Fin m}
    (p : ProductDensity Γ w z j b a T S G) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ProductDensity Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) :=
  ⟨r p.raw, r p.result, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move p.quote),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move p.query),
    of_eq (implication_rename _ _ _ _ _ _ r) (move p.positive)⟩

def ProductDensity.under_guard {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z j b a T S G H : Fin m}
    (p : ProductDensity Γ w z j b a T S G) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (formulaCode w H z b)) (gt : Derives Γ (formulaCode w G z b))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b H G)) :
    ProductDensity Γ w z j b a T S H :=
  ⟨p.raw, p.result, p.quote, p.query, ForcingRelationGuardProof.chain zf _ _ _ _ _ _ _ hw hz ht gt
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ p.query) support p.positive⟩

def ProductBackground {m} (Γ : Context m) (w free args : Fin m) : Prop :=
  ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args)

theorem ProductBackground.map {m l} {Γ : Context m} {Δ : Context l} {w free args : Fin m}
    (fields : ProductBackground Γ w free args) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) : ProductBackground Δ (r w) (r free) (r args) :=
  fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (fields i))

/-- Raise the product and the designated name on the same two renaming maps. -/
theorem ProductDensity.with_raised_sigma {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B n U S G W a f names free index : Fin m} {u : Nat} {left : Fin 10 → Fin m}
    (p : ProductDensity Γ w z j b n U S G)
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B names free left))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (hz : Derives Γ (empty z)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral u index)) (inside : Derives Γ (.mem index a))
    (sigma : Derives Γ (ForcingAtomicMonoImages.route u 40 w names S)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (fields : ProductBackground Γ w free S) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (im : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → im 2 = r (left 2) → im 3 = r (left 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r n) (r j) (r z) (r b) (r B) (r U) (r S) im) →
      ProductDensity Δ (r w) (r z) (r j) (r B) (r n) (im 8) (im 9) (r W) →
      Derives Δ (ForcingAtomicMonoImages.route u 40 (r w) (r (left 8)) (im 9)) →
      ProductBackground Δ (r w) (r (left 9)) (im 9) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf p.query p.positive tables weak hz out ?_
  intro l Δ r im Q zf₁ move mb mf shifted query positive
  have leftMap := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ left r) (move tables)
  refine use r im zf₁ move mb mf shifted
    ⟨r p.raw, Q, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move p.quote), query, positive⟩ ?_ ?_
  · exact bound_name_after_opening (left := r ∘ left) zf₁ leftMap shifted (mb ▸ .eqRefl _) (mf ▸ .eqRefl _)
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move num)) (move inside)
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move sigma))
  · intro i
    exact background_after_opening_at_maps (left := r ∘ left) zf₁ leftMap shifted (mb ▸ .eqRefl _) (mf ▸ .eqRefl _)
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
      i.castSucc.castSucc i.castSucc (fields.map r move i)

theorem with_product_density {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nil args raw Q G : Fin m}
    (p : ProductWitness Γ w z j b nil args raw Q G (quotedMatrix indexProductBody))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ProductDensity Δ (r w) (r z) (r j) (r p.scope) (r p.one) (r (p.outputs 7)) (r (p.images 9)) (r p.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let cart := quotedMatrix (ForcingCohenCoordinates.cartesian (Fin.last 40).castSucc (33 : Fin 41).castSucc (Fin.last 41))
  have shape : quotedMatrix indexProductBody = .conj cart entryDensity := rfl
  have omega := Derives.conjL (.conjL p.opened)
  have zero := Derives.conjL (.conjR (.conjL p.opened))
  have body := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.opened
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false cart entryDensity _ _ _ _ _ _ _ _ _
    omega (of_eq (congrArg (fun H => PureQuotationSyntax.formula H w p.matrix) shape) p.quoted) body.query out ?_
  intro l Δ r x y X Y zf₁ move _ quote parts
  have hω := of_eq (omega_rename _ r) (move omega)
  have h0 := of_eq (empty_rename _ r) (move zero)
  have hx := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR parts))
  have sub := Derives.conjR (.conjR parts)
  have hy := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ sub
  have whole := of_eq (formulaCode_rename _ _ _ _ r) (move (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ body.query))
  let test := OriginalAxiomCodeTest.test false
  have right := ForcingRelationGuardProof.project zf₁ test true _ _ _ X Y _ hω h0 hx hy whole (.conjL parts)
  exact use r zf₁ move ⟨y, Y, quote, sub, ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ hω h0
    (of_eq (formulaCode_rename _ _ _ _ r) (move p.typed)) whole hy
    (of_eq (implication_rename _ _ _ _ _ _ r) (move p.propertyProof)) right⟩

private def productRootData {m} (w z j b a T S G : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (PureQuotationSyntax.formula entryDensity w (v 0)).conj
    ((substituted w T S a j z b (v 0) (v 1)).conj (implication (OriginalAxiomCodeTest.test false) w z b G (v 1)))

private theorem productRootData_rename {m l} (w z j b a T S G : Fin m) (v : Fin 2 → Fin m) (r : Fin m → Fin l) :
    (productRootData w z j b a T S G v).rename r =
      productRootData (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) (r ∘ v) := by
  simp only [productRootData, Formula.rename, PureQuotationSyntax.formula_rename, substituted_rename,
    implication_rename, Function.comp_apply]

def productRoot {m} (w z j b a T S G : Fin m) : Formula m :=
  existsMany 2 (productRootData (old 2 w) (old 2 z) (old 2 j) (old 2 b) (old 2 a)
    (old 2 T) (old 2 S) (old 2 G) (slot 2))

theorem productRoot_rename {m l} (w z j b a T S G : Fin m) (r : Fin m → Fin l) :
    (productRoot w z j b a T S G).rename r =
      productRoot (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) := by
  have slots : lift 2 r ∘ slot 2 = slot 2 := funext (lift_slot 2 r)
  simp only [productRoot, existsMany_rename, productRootData_rename, lift_old, slots]

private theorem product_root {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z j b nil args raw Q G : Fin m}
    (p : ProductWitness Γ w z j b nil args raw Q G (quotedMatrix indexProductBody)) :
    Derives Γ (productRoot w z j p.scope p.one (p.outputs 7) (p.images 9) p.localGuard) := by
  refine with_product_density zf p _ ?_
  intro l Δ r _ _ d
  rw [productRoot_rename]
  let pair := SyntaxAtomSyntax.two d.raw d.result
  apply HornBinderRules.intro_many 2 _ pair
  have slots : assign 2 pair ∘ slot 2 = pair := funext (assign_slot 2 pair)
  rw [productRootData_rename]
  simp only [assign_old, slots]
  exact .conjI d.quote (.conjI d.query d.positive)

/-- Retain the exact weakening maps for the product slot and for each name
parameter through V, Y and I. -/
def AtProductInBound {m} (Γ : Context m) (w z j b B C K a T S G Bot i k i' k' i'' k'' : Fin m)
    (close : ∀ {l}, Context l → (Fin m → Fin l) → Fin l → Fin l → Fin l → Prop := fun Δ r _ _ _ =>
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r K) (r G) (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v y h : Fin 10 → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    v 2 = r i → v 3 = r k → y 2 = r i' → y 3 = r k' → h 2 = r i'' → h 3 = r k'' →
    Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r b) (r B) (r T) (r S) v) →
    Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r B) (r C) (v 8) (v 9) y) →
    Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r j) (r z) (r C) (r K) (y 8) (y 9) h) →
    ProductDensity Δ (r w) (r z) (r j) (r K) (r a) (h 8) (h 9) (r G) →
    close Δ r (r a) (h 8) (h 9)

private theorem product_through_openings {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B C K a T S G V Y I Bot a₁ f₁ T₁ S₁ a₂ f₂ T₂ S₂ a₃ f₃ T₃ S₃ : Fin m}
    {v y i : Fin 10 → Fin m}
    (root : Derives Γ (productRoot w z j b a T S G)) (hz : Derives Γ (empty z))
    (rv : Derives Γ (ForcingWeakenedImages.data w a₁ f₁ z b B T₁ S₁ v)) (gv : OpenGuard Γ w z b B G V)
    (tv : Derives Γ (formulaCode w V z B))
    (ry : Derives Γ (ForcingWeakenedImages.data w a₂ f₂ z B C T₂ S₂ y)) (gy : OpenGuard Γ w z B C gv.localGuard Y)
    (ty : Derives Γ (formulaCode w Y z C))
    (ri : Derives Γ (ForcingWeakenedImages.data w a₃ f₃ z C K T₃ S₃ i)) (gi : OpenGuard Γ w z C K gy.localGuard I)
    (ti : Derives Γ (formulaCode w I z K))
    (finish : AtProductInBound Γ w z j b B C K a T S gi.localGuard Bot (v 2) (v 3) (y 2) (y 3) (i 2) (i 3)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z K gi.localGuard Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z K gi.localGuard Bot
  refine eliminate_objects zf 2 (fun r p => productRootData (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) p) root out ?_
  intro l Δ r v₀ zf₁ move record
  let d : ProductDensity Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) :=
    ⟨v₀ 0, v₀ 1, .conjL record, .conjL (.conjR record), .conjR (.conjR record)⟩
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf₁ d.query d.positive
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move rv)) (mapGuard gv r move)
    (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move tv)) (out.rename r) ?_
  intro k Ξ s vs qv zf₂ up v2 v3 ve subV posV
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  apply of_eq (rename_comp out r s).symm
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf₂ subV posV
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass ry)) (mapGuard gy e pass)
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass ty)) (out.rename e) ?_
  intro n Θ t ys qy zf₃ step y2 y3 ye subY posY
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  apply of_eq (rename_comp out e t).symm
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf₃ subY posY
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ u) (keep ri)) (mapGuard gi u keep)
    (of_eq (empty_rename _ u) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ u) (keep ti)) (out.rename u) ?_
  intro n' Ω h is_ qi zf₄ lift i2 i3 ie subI posI
  let ρ := h ∘ u
  have carry {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F u h) (lift (keep pr))
  have afterV {F : Formula k} (pr : Derives Ξ F) := of_eq (rename_comp F t h) (lift (step pr))
  have afterRoot {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s (h ∘ t)) (afterV (up pr))
  apply of_eq (rename_comp out u h).symm
  apply of_eq (implication_rename _ _ _ _ _ _ ρ).symm
  exact finish ρ (h ∘ t ∘ vs) (h ∘ ys) is_ zf₄ carry
    (congrArg (h ∘ t) v2) (congrArg (h ∘ t) v3) (congrArg h y2) (congrArg h y3) i2 i3
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ (h ∘ t)) (afterV ve))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ h) (lift ye)) ie
    ⟨(h ∘ t ∘ s) d.raw, qi, of_eq (PureQuotationSyntax.formula_rename _ _ _ (h ∘ t ∘ s)) (afterRoot d.quote), subI, posI⟩

/-- Instantiate the three universals on x, p, q in source order. The last
table is [q,p,x,X,...]. Both earlier cons cells are retained so the forced
membership and strengthening tests can be read at their original slots. -/
theorem ProductDensity.at_terms {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G x p q : Fin m} (d : ProductDensity Γ w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (xt : Derives Γ (SyntaxTermSyntax.term w z b x)) (pt : Derives Γ (SyntaxTermSyntax.term w z b p))
    (qt : Derives Γ (SyntaxTermSyntax.term w z b q)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ tx tp : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r x) (r T) tx) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r p) tx tp) →
      OrbitClause entryInputs entryWitnesses Δ (r w) (r z) (r j) (r b) a₂ tp (r S) (r G) (r q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have form : entryDensity = .forallE .set (.forallE .set (.forallE .set (.imp entryInputs entryWitnesses))) := rfl
  exact with_three_guarded_terms entryInputs entryWitnesses zf hw hz hG xt pt qt (form ▸ d.quote)
    d.query d.positive out use

theorem OrbitCover.at_witness {m} {Γ : Context m} {w z j b a T S G : Fin m}
    (h : OrbitCover Γ w z j b a T S G) (zf : ZFContext.Evidence Γ) (eta : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b eta)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      OrbitClause familyTest orbitConditions Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) (r eta) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have shape : orbitSide true = .forallE .set (.imp familyTest orbitConditions) := rfl
  exact with_orbit_clause familyTest orbitConditions zf hw hz hG ht (shape ▸ h.quote)
    h.query h.positive out use

abbrev OrbitProperties.at_witness {m} {Γ : Context m} {w z j b a T S Q G : Fin m}
    (h : OrbitProperties Γ w z j b a T S Q G) := h.cover.at_witness

theorem OrbitClause.at_condition {m} {Γ : Context m} {w z j b a T S G eta : Fin m}
    (c : OrbitClause familyTest orbitConditions Γ w z j b a T S G eta) (zf : ZFContext.Evidence Γ) (p : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b p))
    (qualifies : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      OrbitClause carrierTest edgeAndMember Δ (r w) (r z) (r j) (r b) (r c.next) (r c.table) (r S) (r G) (r p) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have shape : orbitConditions = .forallE .set (.imp carrierTest edgeAndMember) := rfl
  exact with_orbit_clause carrierTest edgeAndMember zf hw hz hG ht (shape ▸ c.right)
    (.conjR (.conjR c.parts)) (c.apply_at zf hw hz hG qualifies) out use

/-- Instantiate I's conditional orbit law with the actual member returned by
    Collection. Its η∈Y atom and its name-domain conjunct are both replayed
    on the orbit query before the condition is inserted. -/
theorem OrbitClause.at_returned_condition {m l : Nat} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b wide guard matrixResult G : Fin l}
    (v : ForcingCollectionSeeds.ReturnedParts row Δ r b wide guard matrixResult G)
    {ar C K M N atom two sym ib jf ub uf : Fin l}
    (member : ForcingCollectionFamilyOpening.RaisedMember Δ (r w) (r z) ar C K b M N atom G two sym ib jf ub uf)
    {width a T S one p : Fin l} (c : OrbitClause familyTest orbitConditions Δ (r w) (r z) width b a T S G member.eta)
    (zf : ZFContext.Evidence Δ) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (four : Derives Δ (SyntaxNumeralSyntax.numeral 4 (r row.four))) (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (hj : Derives Δ (SyntaxNumeralSyntax.numeral 41 width)) (w1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one))
    (w2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two)) (arity : Derives Δ (SyntaxNumeralSyntax.numeral 2 a))
    (symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym)) (hG : Derives Δ (formulaCode (r w) G (r z) b))
    (ht : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b p))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) wide two member.eta))
    (familyAt : Derives Δ (StructuralListFieldSyntax.field (r w) T one member.family))
    (background : ∀ i : Fin 40, Derives Δ (ForcingAtomicMonoImages.route i.val i.val (r w) v.queries.guardFree.direct S))
    (out : Formula l) (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n), ZFContext.Evidence Θ →
      (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      OrbitClause carrierTest edgeAndMember Θ (s (r w)) (s (r z)) (s width) (s b) (s c.next) (s c.table) (s S)
        (s G) (s p) → Derives Θ (out.rename s)) : Derives Δ out := by
  refine c.at_condition zf p hw hz hG ht ?_ out use
  let test := OriginalAxiomCodeTest.test false
  let goal := implication test (r w) (r z) b G c.ante
  have atEta := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  have atY := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw c.termNat c.sourceTableNat
    (SyntaxNumerals.range zf 1 _ _ hw w1) (ForcingCompilerQuotation.numeral_successor zf 1 _ _ w1 w2) c.cons familyAt
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member.query)
  refine v.with_canonical_domain zf hw hz four free hj w2 etaAt (.conjR lists) goal ?_
  intro n Θ s i whole graph args raw result zf₁ move values quoted query positive
  have shape : familyTest = .conj (familyComponent false) (familyComponent true) := rfl
  have atParent := Derives.conjL (.conjR c.parts)
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₁ false (familyComponent false) (familyComponent true)
    _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ s) (move hw))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (of_eq
      (congrArg (fun φ => PureQuotationSyntax.formula φ (r w) c.rawA) shape) c.left)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move atParent)) (goal.rename s) ?_
  intro n₂ Ω t x y X Y zf₂ lift xQuote yQuote both
  let e := t ∘ s
  have pass {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F s t) (lift (move p))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have membership := ForcingCollectionPoint.quoted_bound_member_at zf₂ 2 wt zt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass w2))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass symbol)) xQuote (.conjL (.conjR both))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atEta)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atY))
  have eqMem := SyntaxConstructors.unique zf₂ 3 2 _ _ _ _ wt
    (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ e) (pass member.memberCode)) membership
  have hMem := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eqMem
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass member.positive))
  have scope := SyntaxNumeralSyntax.intro_succ 2 _ _ arity c.succ_
  have eqDom := ForcingAtomicMonoImages.bound_domain_matches_canonical zf₂ ForcingTargetTheory.constructibleNameDomain
    (0 : Fin 3) (fun i => i.castSucc) (fun _ => rfl) wt zt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass scope))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) zt (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atEta))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (background i)))
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (lift values))
    (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (e (r w)) y) orbit_domain_at_zero) yQuote)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift quoted)) (.conjR (.conjR both))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift query))
  have hDom := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm eqDom)
    (of_eq (implication_rename _ _ _ _ _ _ t) (lift positive))
  apply of_eq (rename_comp goal s t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact ForcingProofContext.join zf₂ test _ _ _ _ _ _ _ wt zt (of_eq (formulaCode_rename _ _ _ _ e) (pass hG))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR both)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR both))) (.conjL both) hMem hDom

/-- Apply the transported cover to the two concrete terms. The returned η's
    type comes from its membership query; the caller only supplies its actual p. -/
theorem OrbitCover.at_returned_member {m l : Nat} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b wide guard matrixResult G : Fin l}
    (v : ForcingCollectionSeeds.ReturnedParts row Δ r b wide guard matrixResult G)
    {ar C K M N atom two sym ib jf ub uf : Fin l}
    (member : ForcingCollectionFamilyOpening.RaisedMember Δ (r w) (r z) ar C K b M N atom G two sym ib jf ub uf)
    {width a T S one p : Fin l} (cover : OrbitCover Δ (r w) (r z) width b a T S G)
    (zf : ZFContext.Evidence Δ) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (four : Derives Δ (SyntaxNumeralSyntax.numeral 4 (r row.four))) (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (hj : Derives Δ (SyntaxNumeralSyntax.numeral 41 width)) (w1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one))
    (w2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two)) (arity : Derives Δ (SyntaxNumeralSyntax.numeral 2 a))
    (symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym)) (hG : Derives Δ (formulaCode (r w) G (r z) b))
    (ht : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b p))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) wide two member.eta))
    (familyAt : Derives Δ (StructuralListFieldSyntax.field (r w) T one member.family))
    (background : ∀ i : Fin 40, Derives Δ (ForcingAtomicMonoImages.route i.val i.val (r w) v.queries.guardFree.direct S))
    (out : Formula l) (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (next table : Fin n),
      ZFContext.Evidence Θ → (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      Derives Θ (successor next (s a)) → Derives Θ (StructuralListSyntax.consCode (s (r w)) (s member.eta) (s T) table) →
      OrbitClause carrierTest edgeAndMember Θ (s (r w)) (s (r z)) (s width) (s b) next table (s S)
        (s G) (s p) → Derives Θ (out.rename s)) : Derives Δ out := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member.query)
  have etaTerm := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL tables) (.conjL member.etaAt) (.conjR member.etaAt)
  refine cover.at_witness zf member.eta hw hz hG etaTerm out ?_
  intro n Θ s zf₁ move c
  let atom := member.map s move
  let returned := v.map s move
  refine OrbitClause.at_returned_condition (row := row) (r := s ∘ r) (width := s width) (a := s a)
    (T := s T) (S := s S) (one := s one) (p := s p) returned atom c zf₁ (of_eq (omega_rename _ s) (move hw))
    (of_eq (empty_rename _ s) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move four))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move free)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move w1)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move w2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move arity)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol))
    (of_eq (formulaCode_rename _ _ _ _ s) (move hG)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move ht))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move etaAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move familyAt))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (move (background i))) (out.rename s) ?_
  intro n₂ Ω t zf₂ lift condition
  have pass {P : Formula l} (pr : Derives Δ P) := of_eq (rename_comp P s t) (lift (move pr))
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) (t c.next) (t c.table) zf₂ pass
    (of_eq (successor_rename _ _ t) (lift c.succ_)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (lift c.cons)) condition)

def orbitLiteral : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set, SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match edgeAndMember with
  | .conj edge _ => edge
  | _ => .falsum

def orbitMember : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set, SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match edgeAndMember with
  | .conj _ member => member
  | _ => .falsum

private theorem guard_carrier_tree (H : Formula 41) :
    PureSyntaxQuotation.formulaTree (ForcingCollectionSeeds.guardCarrierQuote H) = ForcingCollectionPoint.memberTree false 40 := rfl

private def quotedCarrier (i : Fin 41) : PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context 41) :=
  .rel .membership (.cons (.bvar .here) (.cons (.fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i)) .nil))

private theorem quoted_carrier_tree (i : Fin 41) :
    PureSyntaxQuotation.formulaTree (quotedCarrier i) = ForcingCollectionPoint.memberTree false i.val := by
  have idx := ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i)
    (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (0 : Fin 1))
  change (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i).index = i.val at idx
  simp only [quotedCarrier, PureSyntaxQuotation.formulaTree, PureSyntaxQuotation.argumentTrees, PureSyntaxQuotation.termTree, idx]
  rfl

private theorem orbit_carrier_tree (H : Formula 41) :
    PureSyntaxQuotation.formulaTree (carrierTestFor H) = ForcingCollectionPoint.memberTree false 33 := by
  have syntaxAt : carrierTestFor H = quotedCarrier ((33 : Fin 40).castSucc) := by
    change Syntax.formula (Syntax.lift (Syntax.lift (Syntax.lift (Syntax.lift (bound := [])
      (fun i : Fin 41 => .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i))))))
      (.mem (Fin.last 44) (33 : Fin 40).castSucc.castSucc.castSucc.castSucc.castSucc) = _
    simp only [Syntax.formula, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc]
    rfl
  rw [syntaxAt]
  exact quoted_carrier_tree _

/-- Discharge the orbit's carrier antecedent from the returned seed's own
    positive guard. Its p is bound at zero; P is free at 40 in the guard and 33 in the orbit. -/
theorem OrbitClause.admit_returned_condition {m l} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b wide guard matrixResult G width a T S p i k sym : Fin l}
    (c : OrbitClause carrierTest edgeAndMember Δ (r w) (r z) width b a T S G p)
    (v : ForcingCollectionSeeds.ReturnedParts row Δ r b wide guard matrixResult G)
    (zf : ZFContext.Evidence Δ) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (hG : Derives Δ (formulaCode (r w) G (r z) b)) (symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym))
    (n40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 i)) (n33 : Derives Δ (SyntaxNumeralSyntax.numeral 33 k))
    (selected : Derives Δ (StructuralListFieldSyntax.field (r w) v.queries.guardBound.direct (r z) p))
    (carrier : Derives Δ (ForcingAtomicMonoImages.route 40 33 (r w) v.queries.guardFree.direct S)) :
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G c.ante) := by
  let out := implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G c.ante
  have atP := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s v.queries.guardFree.direct) (s i) (u 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw (SyntaxNumerals.range zf 40 _ _ hw n40)) out ?_
  intro n Θ s u zf₁ move value
  have atOrbit := ForcingAtomicMonoImages.use_route 40 33 _ _ _ _ _ (u 0)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (move carrier))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n40)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n33))
    (.conjR value)
  have target := ForcingCollectionPoint.quoted_member_at zf₁ false 33 (of_eq (omega_rename _ s) (move hw))
    (of_eq (empty_rename _ s) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n33))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol))
    (of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (s (r w)) (s c.rawA))
      (orbit_carrier_tree ForcingTargetTheory.constructibleNameDomain))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move c.left)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move (.conjL (.conjR c.parts))))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move atP)) atOrbit
  refine (v.map s move).with_carrier zf₁ (of_eq (omega_rename _ s) (move hw)) (of_eq (empty_rename _ s) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ s) (move hG)) (out.rename s) ?_
  intro n₂ Ω t raw result zf₂ lift quoted query positive
  let e := t ∘ s
  have pass {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have source := ForcingCollectionPoint.quoted_member_at zf₂ false 40 wt
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass n40))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass symbol))
    (of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (e (r w)) raw)
      (guard_carrier_tree ForcingTargetTheory.constructibleNameDomain)) quoted) query
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass selected))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift (.conjR value)))
  have same := SyntaxConstructors.unique zf₂ 3 2 _ _ _ _ wt source
    (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ t) (lift target))
  exact of_eq (rename_comp out s t).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same positive))

/-- Under the actual carrier test, project positive atomic membership on the
unchanged witness, bound name and condition (`eta ∈ I` forced at `p`). -/
theorem OrbitClause.with_membership {m} {Γ : Context m} {w z j b a T S G p : Fin m}
    (c : OrbitClause carrierTest edgeAndMember Γ w z j b a T S G p) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (admitted : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw member : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula orbitMember (r w) raw) →
      Derives Δ (substituted (r w) (r c.table) (r S) (r c.next) (r j) (r z) (r b) raw member) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) member) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let pair : OrbitClause carrierTest (.conj orbitLiteral orbitMember) Γ w z j b a T S G p := c
  refine pair.with_guarded_pair zf hw hz hG admitted out ?_
  intro l Δ r x y X Y zf₁ move _ right parts _ positive
  exact use r y Y zf₁ move right (.conjR (.conjR parts)) positive

theorem carrier_route {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w f j K D S : Fin m}
    (hw : Derives Γ (omega w)) (n40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (aligned : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K D))
    (at33 : Derives Γ (ForcingAtomicMonoImages.route 33 33 w D S)) :
    Derives Γ (ForcingAtomicMonoImages.route 40 33 w D S) := by
  refine ForcingPPLeaf.with_carrier_alignment zf _ _ _ _ _ aligned _ ?_
  intro l Δ r i P zf₁ move data
  have fields := Derives.conjL data
  apply of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r).symm
  apply ForcingAtomicMonoImages.intro_route zf₁
  intro n Θ t k g value zf₂ lift nk ng oldAt
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have kValue := StructuralListFieldSyntax.index_subst _ _ _ _ _
    (SyntaxNumerals.unique zf₂ 40 _ _ nk (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass n40))) oldAt
  have same := StructuralListFieldValues.unique zf₂ _ _ _ _ _ wt
    (SyntaxNumerals.range zf₂ 40 _ _ wt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass n40)))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift (.conjR (.conjR fields)))) kValue
  have source := StructuralListFieldSyntax.output_subst _ _ _ _ _ same
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift (.conjL (.conjR fields))))
  exact ForcingAtomicMonoImages.use_route 33 33 _ _ _ _ _ _
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass at33))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (lift (.conjL fields))) ng source

theorem OrbitBackground.guard_routes {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j K b S D : Fin m} (bg : OrbitBackground Γ w z f j K b S)
    (hw : Derives Γ (omega w)) (n40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (same : Derives Γ (.equal D bg.base)) (i : Fin 42) :
    Derives Γ (ForcingAtomicMonoImages.route i.val (initialFreeSlot i).val w D S) := by
  apply route_from_equal_table same
  refine Fin.lastCases ?_ (fun t => Fin.lastCases ?_ (fun u => ?_) t) i
  · exact bg.sigma
  · exact carrier_route zf hw n40 bg.carrier (bg.fields (33 : Fin 40))
  · simpa only [initialFreeSlot, Fin.lastCases_castSucc, Fin.val_castSucc] using bg.fields u

theorem route_known_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w D T x i j : Fin m} {a b : Nat} (hw : Derives Γ (omega w))
    (src : Derives Γ (SyntaxNumeralSyntax.numeral a i)) (dst : Derives Γ (SyntaxNumeralSyntax.numeral b j))
    (atSrc : Derives Γ (StructuralListFieldSyntax.field w D i x))
    (atDst : Derives Γ (StructuralListFieldSyntax.field w T j x)) :
    Derives Γ (ForcingAtomicMonoImages.route a b w D T) := by
  apply ForcingAtomicMonoImages.intro_route zf
  intro l Δ r u v y zf₁ move hu hv read
  have wt := of_eq (omega_rename _ r) (move hw)
  have eqU := SyntaxNumerals.unique zf₁ a (r i) u (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move src)) hu
  have eqV := SyntaxNumerals.unique zf₁ b (r j) v (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move dst)) hv
  have atU := StructuralListFieldSyntax.index_subst _ _ _ _ _ eqU
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atSrc))
  have value := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt (SyntaxNumerals.range zf₁ a _ _ wt hu) atU read
  exact StructuralListFieldSyntax.output_subst _ _ _ _ _ value (StructuralListFieldSyntax.index_subst _ _ _ _ _ eqV
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atDst)))

theorem read_routed_field_backward {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w T U i j x : Fin m} {a b : Nat} (hw : Derives Γ (omega w))
    (route : Derives Γ (ForcingAtomicMonoImages.route a b w T U))
    (ni : Derives Γ (SyntaxNumeralSyntax.numeral a i)) (nj : Derives Γ (SyntaxNumeralSyntax.numeral b j))
    (found : Derives Γ (StructuralListFieldSyntax.field w U j x)) :
    Derives Γ (StructuralListFieldSyntax.field w T i x) := by
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r T) (r i) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw (SyntaxNumerals.range zf _ _ _ hw ni)) _ ?_
  intro l Δ r v zf₁ move old
  have wt := of_eq (omega_rename _ r) (move hw)
  have right := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move nj)
  have routed := ForcingAtomicMonoImages.use_route a b _ _ _ _ _ (v 0) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move route))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move ni)) right (.conjR old)
  have eq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt (SyntaxNumerals.range zf₁ _ _ _ wt right) routed
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move found))
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r).symm (StructuralListFieldSyntax.output_subst _ _ _ _ _ eq (.conjR old))

private theorem same_field_at_target {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w left right args i j x : Fin m} {src dst : Nat} (hw : Derives Γ (omega w))
    (ni : Derives Γ (SyntaxNumeralSyntax.numeral src i)) (nj : Derives Γ (SyntaxNumeralSyntax.numeral dst j))
    (l : Derives Γ (ForcingAtomicMonoImages.route src dst w left args))
    (r : Derives Γ (ForcingAtomicMonoImages.route src dst w right args)) :
    Derives Γ ((StructuralListFieldSyntax.field w left i x).iff (StructuralListFieldSyntax.field w right i x)) := by
  have transfer {L R : Fin m} (source : Derives Γ (ForcingAtomicMonoImages.route src dst w L args))
      (target : Derives Γ (ForcingAtomicMonoImages.route src dst w R args)) :
      Derives Γ ((StructuralListFieldSyntax.field w L i x).imp (StructuralListFieldSyntax.field w R i x)) := by
    let premise := StructuralListFieldSyntax.field w L i x
    apply Derives.impI
    exact read_routed_field_backward (ZFContext.add zf premise) (add hw _) (add target _) (add ni _) (add nj _)
      (ForcingAtomicMonoImages.use_route src dst _ _ _ _ _ _ (add source _) (add ni _) (add nj _) (.hyp (Or.inl rfl)))
  exact .conjI (transfer l r) (transfer r l)

/-- The source assignment is the ground background updated at the selected condition.
    The first forty entries and the carrier are compared on the same product arguments. -/
theorem OrbitBackground.runtime_replacement {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j K b args S condition : Fin m} (bg : OrbitBackground Γ w z f j K b args)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (typed : Derives Γ (termList w f z b S)) (field : Derives Γ (StructuralListFieldSyntax.field w S j condition))
    (shared : ProductBackground Γ w S args) (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w S args)) :
    Derives Γ (ForcingReflexiveImages.replacement w f z b bg.base j condition S) := by
  have baseCarrier := carrier_route zf hw hK bg.carrier (bg.fields 33)
  refine ForcingReflexiveImages.replacement_of_fields zf _ _ _ _ _ _ _ _ hw (SyntaxNumerals.range zf 41 _ _ hw hj)
    (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf) bg.typed typed field ?_
  intro l Δ r i x zf₁ move inside other
  let out := (StructuralListFieldSyntax.field (r w) (r bg.base) i x).iff (StructuralListFieldSyntax.field (r w) (r S) i x)
  have wt := of_eq (omega_rename _ r) (move hw)
  have below := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff zf₁ 42 _ i
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)))) inside
  apply Derives.impE (SyntaxPositionSyntax.below_imp 42 i out ?_) below
  intro k
  apply Derives.impI
  let N := SyntaxNumeralSyntax.numeral k.val i
  let Θ := Context.add N Δ
  let zf₂ := ZFContext.add zf₁ N
  have num : Derives Θ N := .hyp (Or.inl rfl)
  if small : k.val < 40 then
    let u : Fin 40 := ⟨k.val, small⟩
    exact same_field_at_target zf₂ (add wt N) num num
      (add (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (bg.fields u))) N)
      (add (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (shared u))) N)
  else if same : k.val = 40 then
    have n40 : Derives Θ (SyntaxNumeralSyntax.numeral 40 i) := same ▸ num
    refine eliminate_objects zf₂ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj (SyntaxNumeralSyntax.numeral 33 (v 0)))
      (SyntaxNumerals.exists_numeral zf₂ 33 _ (add wt N)) out ?_
    intro d Ξ s v zf₃ step dest
    let e := s ∘ r
    have send {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (step (add (move pr) N))
    simpa only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename, e, Function.comp_apply] using
      (same_field_at_target (x := s x) zf₃ (of_eq (omega_rename _ e) (send hw)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step n40))
        (.conjR dest) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (send baseCarrier))
        (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (send carrier)))
  else
    have last : k.val = 41 := by omega
    have n41 : Derives Θ (SyntaxNumeralSyntax.numeral 41 i) := last ▸ num
    exact .botE (.impE (add other N) (SyntaxNumerals.unique zf₂ 41 _ _ n41 (add (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) N)))

theorem name_route_after_cons {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {u k : Nat} {w head tail names args idx : Fin m}
    (hw : Derives Γ (omega w)) (h : Derives Γ (.mem head w)) (t : Derives Γ (.mem tail w))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral u idx)) (cell : Derives Γ (StructuralListSyntax.consCode w head tail names))
    (source : Derives Γ (ForcingAtomicMonoImages.route u k w tail args)) :
    Derives Γ (ForcingAtomicMonoImages.route (u+1) k w names args) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i j x zf₁ move hi hj read
  have om := of_eq (omega_rename _ r) (move hw)
  have before := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move num)
  have old := StructuralListFieldCons.successor_forward zf₁ _ _ _ _ _ _ _ om (move h) (move t)
    (SyntaxNumerals.range zf₁ _ _ _ om before) (ForcingCompilerQuotation.numeral_successor zf₁ u _ _ before hi)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cell)) read
  exact ForcingAtomicMonoImages.use_route _ _ _ _ _ _ _ x (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move source)) before hj old

/-- Prefix the target table, moving the destination of an existing route. -/
theorem target_route_after_cons {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {u k : Nat} {w source head tail extended pos : Fin m}
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem head w)) (ht : Derives Γ (.mem tail w))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral k pos))
    (cell : Derives Γ (StructuralListSyntax.consCode w head tail extended))
    (route : Derives Γ (ForcingAtomicMonoImages.route u k w source tail)) :
    Derives Γ (ForcingAtomicMonoImages.route u (k+1) w source extended) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i j x zf₁ move hi hj read
  have om := of_eq (omega_rename _ r) (move hw)
  have before := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move num)
  have atTail := ForcingAtomicMonoImages.use_route u k (r w) (r source) (r tail) i (r pos) x
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move route)) hi before read
  exact StructuralListFieldCons.successor_backward zf₁ _ _ _ _ _ _ _ om (move hh) (move ht)
    (SyntaxNumerals.range zf₁ _ _ _ om before) (ForcingCompilerQuotation.numeral_successor zf₁ k _ _ before hj)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cell)) atTail

theorem parent_bound_to_sigma {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b base K parent whole graph args n tail names : Fin m}
    (domain : Derives Γ (ForcingExistDomainImages.data 40 w f j z b base K parent whole graph args))
    (hz : Derives Γ (empty z)) (params : Derives Γ (termList w n z b tail))
    (cell : Derives Γ (StructuralListSyntax.consCode w parent tail names)) :
    Derives Γ (ForcingAtomicMonoImages.route 0 40 w names args) := by
  have inputs := Derives.conjL domain
  have hw := Derives.conjL inputs
  have hk := Derives.conjL (.conjR inputs)
  have hj := Derives.conjL (.conjR (.conjR inputs))
  have term := Derives.conjR (.conjR (.conjR (.conjR (.conjR inputs))))
  have src := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw (SyntaxTerms.range zf _ _ _ _ hw term)
    (.conjL (.conjL (.conjR (.conjR params)))) cell hz
  have dst : Derives Γ (StructuralListFieldSyntax.field w args K parent) :=
    .impE (.conjR (ForcingExistDomainImages.field_iff zf _ _ _ _ _ _ _ _ _ _ _ _ _ domain
      (SyntaxNumerals.less zf 40 41 (by decide) _ _ hk hj))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  exact route_known_fields zf hw hz hk src dst

private theorem route_before_condition {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w f j z b base p S : Fin m} (i : Fin 41)
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p S)) :
    Derives Γ (ForcingAtomicMonoImages.route i.val i.val w S base) := by
  apply ForcingAtomicMonoImages.intro_route zf
  intro l Δ r a d value zf₁ move ha hd field
  have before := i.isLt
  have range := SyntaxNumerals.less zf₁ i.val 42 (by omega) _ _ ha (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h42))
  have other := SyntaxNumerals.different zf₁ i.val 41 (by omega) _ _ ha (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h41))
  have cases_ := Derives.impE (.conjL (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move replace)) range)) field
  have previous : Derives Δ (StructuralListFieldSyntax.field (r w) (r base) a value) :=
    .disjE cases_ (.botE (.impE (add other _) (.conjL (.hyp (Or.inl rfl))))) (.conjR (.hyp (Or.inl rfl)))
  exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf₁ i.val a d ha hd) previous

abbrev route_from_selected_column := @route_before_condition

theorem ProductBackground.select {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z f j b base p S args : Fin m}
    (fields : ProductBackground Γ w base args) (hw : Derives Γ (omega w))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p S)) : ProductBackground Γ w S args :=
  fun i => ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf i.castSucc hj hf replace) (fields i)

private theorem route_into_update {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b base p S : Fin m} (i : Fin 41)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p S)) :
    Derives Γ (ForcingAtomicMonoImages.route i.val i.val w base S) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r a d value zf₁ move ha hd field
  have bound := i.isLt
  have range := SyntaxNumerals.less zf₁ i.val 42 (by omega) _ _ ha (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
  have other := SyntaxNumerals.different zf₁ i.val 41 (by omega) _ _ ha (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
  have updated := Derives.impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move replace)) range)) (.disjR (.conjI other field))
  exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf₁ i.val a d ha hd) updated

theorem reselected_carrier_route {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b base oldTerm newTerm oldFree newFree args : Fin m}
    (hw : Derives Γ (omega w)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (oldUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b base j oldTerm oldFree))
    (newUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b base j newTerm newFree))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w oldFree args)) :
    Derives Γ (ForcingAtomicMonoImages.route 40 33 w newFree args) :=
  ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf 40 hj hf newUpdate)
    (ForcingAtomicMonoImages.route_compose zf hw (route_into_update zf 40 hj hf oldUpdate) carrier)

theorem ProductBackground.unselect {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z f j b base p S args : Fin m}
    (fields : ProductBackground Γ w S args) (hw : Derives Γ (omega w))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p S)) : ProductBackground Γ w base args := by
  exact fun i => ForcingAtomicMonoImages.route_compose zf hw (route_into_update zf i.castSucc hj hf replace) (fields i)

/-- Move the positive equality under the returned guard to the literal atomic
compiler template with operands [child,x] and the selected condition in SOld. -/
theorem returned_equality_on_pair {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b T args G fourteen one twelve K X child p pair S raw result two nil : Fin m}
    (eq : IndexQuery Γ indexEquality w z j b fourteen T args G) (bg : OrbitBackground Γ w z f j K b args)
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b bg.base j p S))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (h40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (h14 : Derives Γ (SyntaxNumeralSyntax.numeral 14 fourteen)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h12 : Derives Γ (SyntaxNumeralSyntax.numeral 12 twelve)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (emptyTable : Derives Γ (termList w z z b nil)) (fixedP : Derives Γ (StructuralListFieldSyntax.field w T z p))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w T one child)) (atX : Derives Γ (StructuralListFieldSyntax.field w T twelve X))
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 child X) pair))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template true ForcingTargetTheory.constructibleOrder) w raw))
    (native : Derives Γ (substituted w pair S two f z b raw result)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result) := by
  have h0 : Derives Γ (SyntaxNumeralSyntax.numeral 0 z) := hz
  have member := SyntaxNumerals.less zf 41 42 (by decide) _ _ h41 h42
  have top : Derives Γ (StructuralListFieldSyntax.field w S j p) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace member)) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have first : Derives Γ (StructuralListFieldSyntax.field w pair z child) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 w _ pair 0 z child hw forest h0)) (.eqRefl _)
  have second : Derives Γ (StructuralListFieldSyntax.field w pair one X) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 w _ pair 1 one X hw forest h1)) (.eqRefl _)
  have eqCode : Derives Γ (.equal eq.result result) := by
    refine ForcingAtomicMonoImages.compare_prefixed_queries zf equalityBoundSlot equalityFreeSlot _ _ returned_equality_template hw hz
      emptyTable h2 h42 h14 h41 ?_ quote eq.quote native eq.query
    intro l Δ r table zf₁ move front tail
    have wt := of_eq (omega_rename _ r) (move hw)
    have compose {i k n : Nat} {D V : Fin m} (pre : Derives Γ (ForcingAtomicMonoImages.route i k w D V))
        (post : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r V) table)) :=
      ForcingAtomicMonoImages.route_compose zf₁ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
    constructor
    · intro i
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => Fin.elim0 u) k) i
      · exact compose (route_known_fields zf hw h0 h1 first atChild) (front 1)
      · exact compose (route_known_fields zf hw h1 h12 second atX) (front 12)
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
      · exact compose (route_known_fields zf hw h41 h0 top fixedP) (front 0)
      · have carrier := carrier_route zf hw h40 bg.carrier (bg.fields (33 : Fin 40))
        exact compose (ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf (40 : Fin 41) h41 h42 replace) carrier) (tail 33)
      · simp only [equalityFreeSlot, Fin.lastCases_castSucc]
        exact compose (ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf h.castSucc h41 h42 replace) (bg.fields h)) (tail h.castSucc)
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eqCode eq.positive

private def membershipBoundSlot : Fin 2 → Fin 45 := Fin.cases 2 (fun _ => 1)
private def membershipFreeSlot : Fin 42 → Fin 45 :=
  Fin.lastCases 0 (Fin.lastCases 37 (fun i : Fin 40 => i.castSucc.addNat 4))

private def membershipSourceSlot : Fin 44 → Fin 45 :=
  Fin.lastCases (Fin.last 42).castSucc.castSucc (Fin.lastCases (Fin.last 43).castSucc
    (Fin.lastCases (Fin.last 44) (Fin.lastCases (old 4 (33 : Fin 41)) (fun i => old 4 i.castSucc))))

private def returnedMembershipBody (R : Formula 42) : Formula 45 :=
  ForcingAtomicRelations.forces false R (fun i => old 4 i.castSucc) (old 4 (33 : Fin 41))
    (Fin.last 43).castSucc (Fin.last 42).castSucc.castSucc (Fin.last 44)

private theorem returned_membership_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate false R).rename membershipSourceSlot = returnedMembershipBody R := by
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename, returnedMembershipBody,
    membershipSourceSlot, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

private theorem returned_membership_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote membershipBoundSlot membershipFreeSlot (ForcingAtomicCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 4) (returnedMembershipBody R)) := by
  rw [← returned_membership_slots, Syntax.rename, ForcingAtomicCode.template_as_source,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingAtomicCode.sourceTemplate false R))
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => Fin.lastCases ?_ (fun v => ?_) h) k) j) i
  all_goals simp only [membershipSourceSlot, membershipFreeSlot, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc, Fin.lastCases_last,
    entryVariables_old, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

private def entryMemberBound : Fin 2 → Fin 45 := Fin.cases 44 (fun _ => 2)
private def entryMemberFree : Fin 42 → Fin 45 :=
  Fin.lastCases 1 (Fin.lastCases 37 (fun i : Fin 40 => i.castSucc.addNat 4))

private def entryMemberSource : Fin 44 → Fin 45 :=
  Fin.lastCases (old 4 (Fin.last 40)) (Fin.lastCases (Fin.last 42).castSucc.castSucc
    (Fin.lastCases (Fin.last 43).castSucc (Fin.lastCases (old 4 (33 : Fin 41)) (fun i => old 4 i.castSucc))))

private def entryMemberBody (R : Formula 42) : Formula 45 :=
  ForcingAtomicRelations.forces false R (fun i => old 4 i.castSucc) (old 4 (33 : Fin 41))
    (Fin.last 42).castSucc.castSucc (old 4 (Fin.last 40)) (Fin.last 43).castSucc

private theorem entry_member_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate false R).rename entryMemberSource = entryMemberBody R := by
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename, entryMemberBody,
    entryMemberSource, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

private theorem entry_member_quotation (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote entryMemberBound entryMemberFree (ForcingAtomicCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 4) (entryMemberBody R)) := by
  rw [← entry_member_slots, Syntax.rename, ForcingAtomicCode.template_as_source,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingAtomicCode.sourceTemplate false R))
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => Fin.lastCases ?_ (fun v => ?_) h) k) j) i
  all_goals simp only [entryMemberSource, entryMemberFree, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc, Fin.lastCases_last,
    entryVariables_old, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

private theorem entry_member_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    andSide (impSide (allBody (allBody (allBody (quotedMatrix (ForcingCollectionEntry.denseWithInitial R H seed))))) false) false =
      Syntax.formula (entryVariables 41 4) (entryMemberBody R) := rfl

private theorem entry_member_template :
    ForcingAtomicMonoImages.routedQuote entryMemberBound entryMemberFree
      (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) =
      ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 41) entryInputForcedMember :=
  (entry_member_quotation _).trans (congrArg ForcingAtomicMonoImages.prefixQuote
    (entry_member_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)).symm)

private def entryBelowBound : Fin 1 → Fin 45 := fun _ => 0

private def entryBelowFree : Fin 42 → Fin 45 :=
  Fin.lastCases 1 (Fin.lastCases 37 (fun i : Fin 40 => i.castSucc.addNat 4))

private def entryBelowBody (R : Formula 42) : Formula 45 :=
  ReplacementPredicates.rel R (fun i => old 4 i.castSucc) (Fin.last 44) (Fin.last 43).castSucc

private theorem entry_below_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    andSide (andSide (impSide (allBody (allBody (allBody (quotedMatrix
      (ForcingCollectionEntry.denseWithInitial R H seed))))) false) true) true =
      Syntax.formula (entryVariables 41 4) (entryBelowBody R) := rfl

private theorem entry_below_quotation (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote entryBelowBound entryBelowFree (ForcingGuardCode.template true R) =
      ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 4) (entryBelowBody R)) := by
  rw [ForcingGuardCode.template_source, entryBelowBody]
  change ForcingAtomicMonoImages.routedQuote entryBelowBound entryBelowFree
    (Syntax.formula _ (ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc)
      (Fin.last 42) (Fin.last 41).castSucc)) = _
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_castSucc, Fin.lastCases_last, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
    entryBelowBound, entryBelowFree]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

private theorem entry_below_template :
    ForcingAtomicMonoImages.routedQuote entryBelowBound entryBelowFree
      (ForcingGuardCode.template true ForcingTargetTheory.constructibleOrder) =
      ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 41) entryInputBelow :=
  (entry_below_quotation _).trans (congrArg ForcingAtomicMonoImages.prefixQuote
    (entry_below_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)).symm)

/-- Compare the ordinary q ≤ p guard with the third entry-input leaf on
    the actual [q,p,x,X] table and the canonical free arguments. -/
theorem compare_entry_below_queries {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b one four f j nil D F T U raw code guardQuery O : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (bound : Derives Γ (ForcingAtomicMonoImages.route 0 0 w D T))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (selected : Derives Γ (ForcingAtomicMonoImages.route 41 1 w F T))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true ForcingTargetTheory.constructibleOrder) w raw))
    (target : Derives Γ (PureQuotationSyntax.formula entryInputBelow w code))
    (guardAt : Derives Γ (substituted w D F one f z b raw guardQuery))
    (entryAt : Derives Γ (substituted w T U four j z b code O)) :
    Derives Γ (.equal O guardQuery) := by
  refine ForcingAtomicMonoImages.compare_prefixed_queries zf entryBelowBound entryBelowFree _ _
    entry_below_template hw hz emptyTable h1 h42 h4 h41 ?_ source target guardAt entryAt
  intro l Δ r flat zf₁ move front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have compose {i k n : Nat} {V W : Fin m}
      (pre : Derives Γ (ForcingAtomicMonoImages.route i k w V W))
      (post : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r W) flat)) :=
    ForcingAtomicMonoImages.route_compose zf₁ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    exact compose bound (front 0)
  · intro i
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
    · exact compose selected (front 1)
    · exact compose carrier (tail 33)
    · simpa only [entryBelowFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
        compose (background h) (tail h.castSucc)

/-- Corresponding fields of the actual name table and the product-density
valuation [q,p,x,product] with canonical free arguments [background,σ]. -/
structure EntryMemberTables {m} (Γ : Context m) (w names free table args : Fin m) : Prop where
  sigma : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args)
  name : Derives Γ (ForcingAtomicMonoImages.route 0 2 w names table)
  condition : Derives Γ (ForcingAtomicMonoImages.route 41 1 w free table)
  carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args)
  background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args)

theorem entry_member_from_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f b names free G Aq j one four nil table args raw A : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (emptyTable : Derives Γ (termList w z z b nil))
    (read : Derives Γ (ForcingCollectionFamilyCompiler.memberRead ForcingTargetTheory.constructibleOrder w z f b names free Aq))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Aq))
    (routes : EntryMemberTables Γ w names free table args)
    (quote : Derives Γ (PureQuotationSyntax.formula entryInputForcedMember w raw))
    (query : Derives Γ (substituted w table args four j z b raw A)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G A) := by
  let R := ForcingTargetTheory.constructibleOrder
  let out := implication (OriginalAxiomCodeTest.test false) w z b G A
  refine eliminate_objects zf 6 (fun r v => ForcingCollectionFamilyCompiler.memberReadFields R (r w) (r z) (r f)
    (r b) (r names) (r free) (r Aq) v) read out ?_
  intro l Δ r v zf₁ move actual
  have om := of_eq (omega_rename _ r) (move hw)
  have num {i : Nat} {N : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral i N)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h)
  have h0 := num (i := 0) hz
  have one_ := num h1
  have x := Derives.conjL (.conjR actual)
  have sigma := Derives.conjL (.conjR (.conjR actual))
  have rest := Derives.conjR (.conjR (.conjR actual))
  have forest := Derives.conjL (.conjR rest)
  have pairSigma := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 2 (r w) _ (v 4) 0 (r z) (v 2) om forest h0)) (.eqRefl _)
  have pairX := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 2 (r w) _ (v 4) 1 (r one) (v 1) om forest one_)) (.eqRefl _)
  have route {i j : Nat} {T U : Fin m} (h : Derives Γ (ForcingAtomicMonoImages.route i j w T U)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move h)
  have sigmaTo := ForcingAtomicMonoImages.route_compose zf₁ om (route_known_fields zf₁ om h0 (.conjL actual) pairSigma sigma) (route routes.sigma)
  have xTo := ForcingAtomicMonoImages.route_compose zf₁ om (route_known_fields zf₁ om one_ h0 pairX x) (route routes.name)
  have same : Derives Δ (.equal (r A) (r Aq)) := by
    refine ForcingAtomicMonoImages.compare_prefixed_queries zf₁ entryMemberBound entryMemberFree _ _ entry_member_template om h0
      (of_eq (termList_rename _ _ _ _ _ r) (move emptyTable)) (.conjL (.conjR (.conjR rest))) (num hf) (num h4) (num hj)
      ?_ (.conjL rest) (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote))
      (.conjR (.conjR (.conjR rest))) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
    intro n Θ s flat zf₂ step front tail
    have wt := of_eq (omega_rename _ s) (step om)
    have compose {i j k : Nat} {T U : Fin l} (pre : Derives Δ (ForcingAtomicMonoImages.route i j (r w) T U))
        (post : Derives Θ (ForcingAtomicMonoImages.route j k (s (r w)) (s U) flat)) :=
      ForcingAtomicMonoImages.route_compose zf₂ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (step pre)) post
    constructor
    · intro i
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => Fin.elim0 t) k) i
      · exact compose sigmaTo (tail 40)
      · exact compose xTo (front 2)
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
      · exact compose (route routes.condition) (front 1)
      · exact compose (route routes.carrier) (tail 33)
      · simpa only [entryMemberFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
          compose (route (routes.background h)) (tail h.castSucc)
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same)
    (of_eq (implication_rename _ _ _ _ _ _ r) (move positive))

private def diagonalOrderBound : Fin 1 → Fin 42 := fun _ => 0

private def diagonalOrderFree : Fin 42 → Fin 42 :=
  Fin.lastCases 0 (Fin.lastCases 34 (fun i : Fin 40 => i.castSucc.addNat 1))

private def diagonalOrderBody (R : Formula 42) : Formula 42 :=
  ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc) (Fin.last 41) (Fin.last 41)

/-- The fixed q ≤ q consequent, with q bound and the 41 canonical free slots. -/
def diagonalOrderQuote (R : Formula 42) :
    PureSyntaxQuotation.Fm (fo_bound_context 1) (fo_bound_context 41) :=
  Syntax.formula (entryVariables 41 1) (diagonalOrderBody R)

private theorem diagonal_order_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote diagonalOrderBound diagonalOrderFree
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
      ForcingAtomicMonoImages.prefixQuote (diagonalOrderQuote R) := by
  have reversed : ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder R) =
      ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc)
        (Fin.last 41).castSucc (Fin.last 42) :=
    ForcingExistGuardsCode.reverse_relation R _ _ _
  rw [ForcingGuardCode.template_source, reversed, diagonalOrderQuote, diagonalOrderBody]
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  have oldVar (i : Fin 41) : entryVariables 41 1 i.castSucc = .fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable i) := entryVariables_old 1 i
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_castSucc, Fin.lastCases_last, oldVar, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
    diagonalOrderBound, diagonalOrderFree]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

/-- Compare two actual substitutions after the caller has established the
    diagonal assignment, including its condition and carrier fields. -/
theorem compare_diagonal_order_queries {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula 42)
    {w z b one targetOne f j nil D F T U raw code Order Refl : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (ht : Derives Γ (SyntaxNumeralSyntax.numeral 1 targetOne))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (bound : Derives Γ (ForcingAtomicMonoImages.route 0 0 w D T))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (selected : Derives Γ (ForcingAtomicMonoImages.route 41 0 w F T))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) w raw))
    (target : Derives Γ (PureQuotationSyntax.formula (diagonalOrderQuote R) w code))
    (atOrder : Derives Γ (substituted w D F one f z b raw Order))
    (atRefl : Derives Γ (substituted w T U targetOne j z b code Refl)) :
    Derives Γ (.equal Refl Order) := by
  refine ForcingAtomicMonoImages.compare_prefixed_queries zf diagonalOrderBound diagonalOrderFree _ _
    (diagonal_order_quote R) hw hz emptyTable h1 h42 ht h41 ?_ source target atOrder atRefl
  intro l Δ r flat zf₁ move front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have compose {i k n : Nat} {X V : Fin m}
      (p : Derives Γ (ForcingAtomicMonoImages.route i k w X V))
      (q : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r V) flat)) :=
    ForcingAtomicMonoImages.route_compose zf₁ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)) q
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    exact compose bound (front 0)
  · intro i
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
    · exact compose selected (front 0)
    · exact compose carrier (tail 33)
    · simpa only [diagonalOrderFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
        compose (background h) (tail h.castSucc)

private def swapGuardBound : Fin 1 → Fin 43 := fun _ => 42

private def swapGuardFree : Fin 42 → Fin 43 :=
  Fin.lastCases 0 (fun i : Fin 41 => i.castSucc.addNat 1)

private theorem swap_guard_quotation (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote swapGuardBound swapGuardFree (ForcingGuardCode.template true R) =
      ForcingAtomicMonoImages.prefixQuote (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) := by
  rw [ForcingGuardCode.relation_template R, ForcingGuardCode.relation_template (ForcingExistGuardsCode.reverseOrder R)]
  unfold ForcingExistGuardsCode.reverseOrder
  rw [Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [swapGuardBound, swapGuardFree, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals rfl

/-- Compare the original ordinary guard R(q,p) to the reversed template
    with bound p and selected free term q, in the same target proof scope. -/
theorem compare_swapped_order_guards {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula 42)
    {w z b one otherOne f nil Qs Qf Ps Pf raw code orderQuery reversedQuery : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hOther : Derives Γ (SyntaxNumeralSyntax.numeral 1 otherOne))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (q : Derives Γ (ForcingAtomicMonoImages.route 0 41 w Qs Pf))
    (p : Derives Γ (ForcingAtomicMonoImages.route 41 0 w Qf Ps))
    (sameBackground : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w Qf Pf))
    (ordinary : Derives Γ (PureQuotationSyntax.formula (ForcingGuardCode.template true R) w raw))
    (reversed : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) w code))
    (atOrdinary : Derives Γ (substituted w Qs Qf one f z b raw orderQuery))
    (atReversed : Derives Γ (substituted w Ps Pf otherOne f z b code reversedQuery)) :
    Derives Γ (.equal reversedQuery orderQuery) := by
  refine ForcingAtomicMonoImages.compare_prefixed_queries zf swapGuardBound swapGuardFree _ _
    (swap_guard_quotation R) hw hz emptyTable h1 h42 hOther h42 ?_ ordinary reversed atOrdinary atReversed
  intro l Δ r flat zf₁ move front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have compose {i k n : Nat} {X Y : Fin m}
      (pre : Derives Γ (ForcingAtomicMonoImages.route i k w X Y))
      (post : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r Y) flat)) :=
    ForcingAtomicMonoImages.route_compose zf₁ wt
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    exact compose q (tail 41)
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact compose p (front 0)
    · simpa only [swapGuardFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
        compose (sameBackground k) (tail k.castSucc)

theorem reverse_order_on_selected_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b nil old new p q a h n u A H N v G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (termList w z z b nil))
    (atOld : Derives Γ (StructuralListFieldSyntax.field w old j p))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b old j q new))
    (ordinary : Derives Γ (ForcingGuardOpening.result true ForcingTargetTheory.constructibleOrder w z f b q old a h n u))
    (reverse : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      w z f b p new A H N v))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G u)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G v) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G v
  have inside := SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf
  have atNew : Derives Γ (StructuralListFieldSyntax.field w new j q) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace inside)) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  refine ForcingDensityGuards.with_direct_guard zf true ForcingTargetTheory.constructibleOrder
    _ _ _ _ _ _ _ _ _ _ ordinary out ?_
  intro l Δ r one raw Qs zf₁ move h1 quote source oldQuery
  refine ForcingDensityGuards.with_direct_guard zf₁ true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
    _ _ _ _ _ _ _ _ _ _ (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move reverse)) (out.rename r) ?_
  intro d Θ s other code Ps zf₂ lift hOther swap target newQuery
  let e := s ∘ r
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have wt := of_eq (omega_rename _ e) (keep hw)
  have zt := of_eq (empty_rename _ e) (keep hz)
  have atQ := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 1 _ _ Qs 0 _ (r q)
    (of_eq (omega_rename _ r) (move hw)) source (of_eq (empty_rename _ r) (move hz)))) (.eqRefl _)
  have atP := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ Ps 0 _ (e p) wt target zt)) (.eqRefl _)
  have jn := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hj)
  have toQ := route_known_fields (a := 0) (b := 41) zf₂ wt zt jn
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift atQ))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (keep atNew))
  have toP := route_known_fields (a := 41) (b := 0) zf₂ wt jn zt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (keep atOld)) atP
  have same := compare_swapped_order_guards zf₂ ForcingTargetTheory.constructibleOrder wt zt
    (of_eq (termList_rename _ _ _ _ _ e) (keep emptyTable)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift h1))
    hOther (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hf)) toQ toP
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (keep (route_into_update zf i hj hf replace)))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift quote)) swap
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift oldQuery)) newQuery
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same)
    (of_eq (implication_rename _ _ _ _ _ _ e) (keep positive))

private def orbitMemberFor (R : Formula 42) (H : Formula 41) :
    PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context 41) :=
  let edges := boundSide (ForcingCollectionFamilyBound.nameFamilyBodyForOrder R H) true
  andSide (impSide (allBody (impSide (allBody edges) true)) true) true

private theorem returned_membership_projection (R : Formula 42) (H : Formula 41) :
    orbitMemberFor R H = Syntax.formula (entryVariables 41 4) (returnedMembershipBody R) := rfl

private theorem returned_membership_template :
    ForcingAtomicMonoImages.routedQuote membershipBoundSlot membershipFreeSlot
      (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) =
      ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 41) orbitMember :=
  (returned_membership_quote _).trans (congrArg ForcingAtomicMonoImages.prefixQuote
    (returned_membership_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain).symm)

/-- The two universal instantiations of the orbit, on the actual table [p,η,I,Y]. -/
structure OrbitMemberFields {m} (Γ : Context m) (w z one two size base table p eta : Fin m) : Prop where
  arity : Derives Γ (SyntaxNumeralSyntax.numeral 4 size)
  condition : Derives Γ (StructuralListFieldSyntax.field w table z p)
  witness : Derives Γ (StructuralListFieldSyntax.field w table one eta)
  bound : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ {I}, Derives Δ (StructuralListFieldSyntax.field (r w) (r base) (r z) I) →
    Derives Δ (StructuralListFieldSyntax.field (r w) (r table) (r two) I)

theorem OrbitMemberFields.map {m l} {Γ : Context m} {Δ : Context l} {w z one two size base table p eta : Fin m}
    (slots : OrbitMemberFields Γ w z one two size base table p eta) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OrbitMemberFields Δ (r w) (r z) (r one) (r two) (r size) (r base) (r table) (r p) (r eta) :=
  ⟨of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move slots.arity),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move slots.condition),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move slots.witness),
    fun t zf step => slots.bound (t ∘ r) zf (fun pr => of_eq (rename_comp _ r t) (step (move pr)))⟩

private theorem orbit_member_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z one two size base etaTable table p eta : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 4 size))
    (baseNat : Derives Γ (.mem base w)) (etaNat : Derives Γ (.mem eta w)) (pNat : Derives Γ (.mem p w))
    (ec : Derives Γ (StructuralListSyntax.consCode w eta base etaTable))
    (pc : Derives Γ (StructuralListSyntax.consCode w p etaTable table)) :
    OrbitMemberFields Γ w z one two size base table p eta := by
  have zw := SyntaxNumerals.range zf 0 _ _ hw hz
  have ow := SyntaxNumerals.range zf 1 _ _ hw h1
  have step₁ := ForcingCompilerQuotation.numeral_successor zf 0 _ _ hz h1
  have step₂ := ForcingCompilerQuotation.numeral_successor zf 1 _ _ h1 h2
  have tailNat := StructuralConsCore.range zf _ _ _ _ hw ec
  have etaAt := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw etaNat baseNat ec hz
  refine ⟨width, StructuralListFieldCons.zero_value zf _ _ _ _ _ hw pNat tailNat pc hz,
    StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pNat tailNat zw step₁ pc etaAt, ?_⟩
  intro l Δ r zf₁ move I atI
  have wt := of_eq (omega_rename _ r) (move hw)
  have push {h A D k n x : Fin l} (hn : Derives Δ (.mem h (r w))) (an : Derives Δ (.mem A (r w)))
      (kn : Derives Δ (.mem k (r w))) (next : Derives Δ (successor n k)) (cell : Derives Δ (StructuralListSyntax.consCode (r w) h A D))
      (read : Derives Δ (StructuralListFieldSyntax.field (r w) A k x)) :=
    StructuralListFieldCons.successor_backward zf₁ _ _ _ _ _ _ _ wt hn an kn next cell read
  exact push (move pNat) (move tailNat) (move ow) (of_eq (successor_rename _ _ r) (move step₂))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move pc))
    (push (move etaNat) (move baseNat) (move zw) (of_eq (successor_rename _ _ r) (move step₁))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move ec)) atI)

structure PointMember {m} (Γ : Context m) (w z f b names free G Aq : Fin m) : Prop where
  omega : Derives Γ (omega w)
  zero : Derives Γ (empty z)
  width : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)
  read : Derives Γ (ForcingCollectionFamilyCompiler.memberRead ForcingTargetTheory.constructibleOrder w z f b names free Aq)
  positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Aq)

/-- Raise the original positive membership query through the actual inner
    opening and read the renamed operands in the new tables. -/
theorem with_inner_raised_point_member {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a f b B T S G H W L Q : Fin m} {images : Fin 10 → Fin m}
    (point : PointMember Γ w z f b T S G Q)
    (active : Derives Γ (ForcingCollectionFamilyCompiler.memberProgram ForcingTargetTheory.constructibleOrder w z a L))
    (oldQuery : Derives Γ (substituted w T S a f z b L Q))
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B T S images))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (U : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (images 8)) (r (images 9)) (r a) (r f) (r z) (r B) (r L) U) →
      PointMember Δ (r w) (r z) (r f) (r B) (r (images 8)) (r (images 9)) (r H) U →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine ForcingSeparationConstructible.with_raised_query_root zf w z a f b B T S G W L Q images
    point.zero tables weak oldQuery point.positive out ?_
  intro l Δ r U zf₁ move actual raised
  have hw := of_eq (omega_rename _ r) (move point.omega)
  have hz := of_eq (empty_rename _ r) (move point.zero)
  have hf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move point.width)
  have program := of_eq (ForcingCollectionFamilyCompiler.memberProgram_rename _ _ _ _ _ r) (move active)
  have read := ForcingCollectionFamilyCompiler.member_at_query zf₁ ForcingTargetTheory.constructibleOrder
    hw hz hf program actual
  have typedW := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak))
  have root := ForcingRelationGuardProof.chain zf₁ (OriginalAxiomCodeTest.test false)
    (r w) (r z) (r B) (r H) (r W) U hw hz
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) typedW
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ actual)
    (of_eq (implication_rename _ _ _ _ _ _ r) (move support)) raised
  exact use r U zf₁ move actual ⟨hw, hz, hf, read, root⟩

theorem PointMember.map {m l} {Γ : Context m} {Δ : Context l} {w z f b names free G Aq : Fin m}
    (h : PointMember Γ w z f b names free G Aq) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    PointMember Δ (r w) (r z) (r f) (r b) (r names) (r free) (r G) (r Aq) :=
  ⟨of_eq (omega_rename _ r) (move h.omega), of_eq (empty_rename _ r) (move h.zero),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.width),
    of_eq (ForcingCollectionFamilyCompiler.memberRead_rename _ _ _ _ _ _ _ _ r) (move h.read),
    of_eq (implication_rename _ _ _ _ _ _ r) (move h.positive)⟩

private theorem entry_carrier_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    andSide (andSide (impSide (allBody (allBody (allBody (quotedMatrix
      (ForcingCollectionEntry.denseWithInitial R H seed))))) false) true) false =
      Syntax.formula (entryVariables 41 4) (.mem (Fin.last 44) (old 4 (33 : Fin 41))) := rfl

private theorem entry_carrier_syntax :
    Syntax.formula (entryVariables 41 4) (.mem (Fin.last 44) (old 4 (33 : Fin 41))) =
      quotedCarrier (33 : Fin 41) := by
  simp only [Syntax.formula, old, entryVariables, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

private theorem entry_carrier_tree :
    PureSyntaxQuotation.formulaTree entryInputCarrier = ForcingCollectionPoint.memberTree false 33 :=
  (congrArg PureSyntaxQuotation.formulaTree ((entry_carrier_projection ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain
    (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)).trans
      entry_carrier_syntax)).trans (quoted_carrier_tree (33 : Fin 41))

/-- Move the same guarded q ∈ P proof to the actual carrier leaf of the
    entry clause, where q is bound and P is free slot 33. -/
theorem entry_carrier_from_member {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b table next args G q pos carrier Native raw Entry : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos))
    (atQ : Derives Γ (StructuralListFieldSyntax.field w table z q))
    (atArgs : Derives Γ (StructuralListFieldSyntax.field w args pos carrier))
    (native : Derives Γ (ForcingMemberGuardOpening.result w q carrier Native))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Native))
    (quoted : Derives Γ (PureQuotationSyntax.formula entryInputCarrier w raw))
    (query : Derives Γ (substituted w table args next j z b raw Entry)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Entry) := by
  let test := OriginalAxiomCodeTest.test false
  let out := implication test w z b G Entry
  refine eliminate_objects zf 1 (fun r v => (SyntaxAtomSyntax.zeroScalar (r w) (v 0)).conj
    (SyntaxAtomSyntax.memberCode (r w) (v 0) (r q) (r carrier) (r Native))) native out ?_
  intro l Δ r v zf₁ move actual
  have tree := of_eq (congrArg (fun tr => OriginalTreeQuotationSyntax.tree tr (r w) (r raw)) entry_carrier_tree)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quoted))
  have wt := of_eq (omega_rename _ r) (move hw)
  have entry := ForcingCollectionPoint.quoted_member_at zf₁ false 33 wt (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h33)) (.conjL actual) tree
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atQ))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atArgs))
  have same := SyntaxConstructors.unique zf₁ 3 2 _ _ _ _ wt (.conjR actual) entry
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same
      (of_eq (implication_rename _ _ _ _ _ _ r) (move positive)))

private theorem entry_below_from_guard {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b names free table args q G headRaw head node guardQ four nil raw O : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (emptyTable : Derives Γ (termList w z z b nil))
    (atQ : Derives Γ (StructuralListFieldSyntax.field w table z q))
    (routes : EntryMemberTables Γ w names free table args)
    (opened : Derives Γ (ForcingGuardOpening.result true ForcingTargetTheory.constructibleOrder
      w z f b q free headRaw head node guardQ))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guardQ))
    (quoted : Derives Γ (PureQuotationSyntax.formula entryInputBelow w raw))
    (query : Derives Γ (substituted w table args four j z b raw O)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  refine ForcingDensityGuards.with_direct_guard zf true ForcingTargetTheory.constructibleOrder
    _ _ _ _ _ _ _ _ _ _ opened _ ?_
  intro l Δ r n code D zf₁ move num guardQuote forest guardAt
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have sourceHead := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 1 _ _ D 0 _ (r q) wt forest zt)) (.eqRefl _)
  have boundAt := route_known_fields (a := 0) (b := 0) zf₁ wt zt zt sourceHead
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atQ))
  have same := compare_entry_below_queries zf₁ wt zt (of_eq (termList_rename _ _ _ _ _ r) (move emptyTable))
    num (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h4))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) boundAt
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (routes.background i)))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move routes.carrier))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move routes.condition))
    guardQuote (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quoted)) guardAt
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same)
      (of_eq (implication_rename _ _ _ _ _ _ r) (move positive)))

/-- Identify the member and order slots after prepending q, p and x. -/
theorem PointMember.entry_tables_at_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b G names free args Aq one two base tx tp a x p q : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (fields : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args))
    (c : OrbitClause entryInputs entryWitnesses Γ w z j b a tp args G q)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 c.next))
    (bn : Derives Γ (.mem base w))
    (xn : Derives Γ (.mem x w)) (pn : Derives Γ (.mem p w))
    (cx : Derives Γ (StructuralListSyntax.consCode w x base tx)) (cp : Derives Γ (StructuralListSyntax.consCode w p tx tp))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w names z x))
    (sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args))
    (atP : Derives Γ (StructuralListFieldSyntax.field w free j p)) :
    EntryMemberTables Γ w names free c.table args := by
  have hw := point.omega
  have hz := point.zero
  have positions := orbit_member_fields zf hw hz h1 h2 h4 (StructuralConsCore.range zf _ _ _ _ hw cx) pn c.termNat cp c.cons
  have rootX := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw xn bn cx hz
  have xAtEntry := positions.bound id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) rootX
  exact ⟨
    sigmaAt, route_known_fields zf hw hz h2 xAt xAtEntry,
    route_known_fields zf hw hj h1 atP positions.witness,
    carrier, fields⟩

theorem PointMember.entry_tables_at_clause {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j K b G names free args Aq one two base tx tp a x p q original : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K original))
    (fields : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w original args))
    (c : OrbitClause entryInputs entryWitnesses Γ w z j b a tp args G q)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 c.next))
    (bn : Derives Γ (.mem base w))
    (xn : Derives Γ (.mem x w)) (pn : Derives Γ (.mem p w))
    (cx : Derives Γ (StructuralListSyntax.consCode w x base tx)) (cp : Derives Γ (StructuralListSyntax.consCode w p tx tp))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w names z x))
    (sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b original j p free)) :
    EntryMemberTables Γ w names free c.table args := by
  have hw := point.omega
  have hf := point.width
  have member := SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf
  have atP : Derives Γ (StructuralListFieldSyntax.field w free j p) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace member)) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have prefix_ (i : Fin 41) := route_before_condition zf i hj hf replace
  exact point.entry_tables_at_fields zf
    (ForcingAtomicMonoImages.route_compose zf hw (prefix_ 40) (carrier_route zf hw hk carrier (fields 33)))
    (fun i => ForcingAtomicMonoImages.route_compose zf hw (prefix_ i.castSucc) (fields i))
    c hj h1 h2 h4 bn xn pn cx cp xAt sigmaAt atP

/-- First leaf of EntryInputProofs on the very cons cells exposed by
ProductDensity.at_terms. The new position of p is one and that of x is two. -/
theorem PointMember.at_clause {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j K b G names free args Aq nil one two base tx tp a x p q raw A : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (bg : OrbitBackground Γ w z f j K b args) (c : OrbitClause entryInputs entryWitnesses Γ w z j b a tp args G q)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 c.next))
    (emptyTable : Derives Γ (termList w z z b nil)) (bn : Derives Γ (.mem base w))
    (xn : Derives Γ (.mem x w)) (pn : Derives Γ (.mem p w))
    (cx : Derives Γ (StructuralListSyntax.consCode w x base tx)) (cp : Derives Γ (StructuralListSyntax.consCode w p tx tp))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w names z x))
    (sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b bg.base j p free))
    (quote : Derives Γ (PureQuotationSyntax.formula entryInputForcedMember w raw))
    (query : Derives Γ (substituted w c.table args c.next j z b raw A)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G A) := by
  have routes := point.entry_tables_at_clause zf bg.carrier bg.fields c hj hk h1 h2 h4 bn xn pn cx cp xAt sigmaAt replace
  exact entry_member_from_read zf point.omega point.zero point.width hj h1 h4 emptyTable point.read point.positive routes quote query

/-- All three antecedents of the density clause on one selected condition.
The ordinary order guard is read on the same free table as the member compiler. -/
theorem PointMember.entry_inputs {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b names free G Aq a tp args q one nil pos carrier Native
      headRaw head node guardQ : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (c : OrbitClause entryInputs entryWitnesses Γ w z j b a tp args G q)
    (routes : EntryMemberTables Γ w names free c.table args)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 c.next)) (emptyTable : Derives Γ (termList w z z b nil))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w args pos carrier))
    (native : Derives Γ (ForcingMemberGuardOpening.result w q carrier Native))
    (member : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Native))
    (opened : Derives Γ (ForcingGuardOpening.result true ForcingTargetTheory.constructibleOrder
      w z f b q free headRaw head node guardQ))
    (below : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guardQ)) :
    EntryInputProofs c := by
  have atQ := StructuralListFieldCons.zero_value zf _ _ _ _ _ point.omega c.termNat c.sourceTableNat c.cons point.zero
  intro l Δ r rawA rawM rawO A M O zf₁ move quoteA quoteM quoteO subA subM subO
  let pt := point.map r move
  have transport {i k : Nat} {F T : Fin m} (field : Derives Γ (ForcingAtomicMonoImages.route i k w F T)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move field)
  have fields : EntryMemberTables Δ (r w) (r names) (r free) (r c.table) (r args) :=
    ⟨transport routes.sigma, transport routes.name, transport routes.condition, transport routes.carrier,
      fun i => transport (routes.background i)⟩
  have width := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)
  have arity := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h4)
  have emptyTerms := of_eq (termList_rename _ _ _ _ _ r) (move emptyTable)
  have first := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atQ)
  refine ⟨entry_member_from_read zf₁ pt.omega pt.zero pt.width width
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)) arity emptyTerms pt.read pt.positive fields quoteA subA, ?_, ?_⟩
  · exact entry_carrier_from_member zf₁ pt.omega pt.zero
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h33)) first
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atCarrier))
      (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ r) (move native))
      (of_eq (implication_rename _ _ _ _ _ _ r) (move member)) quoteM subM
  · exact entry_below_from_guard zf₁ pt.omega pt.zero pt.width width arity emptyTerms first fields
      (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move opened))
      (of_eq (implication_rename _ _ _ _ _ _ r) (move below)) quoteO subO

/-- Move the checked orbit membership to the original atomic compiler query
on [I, eta] with the same returned condition in the selected free table. -/
theorem returned_membership_on_pair {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b T args G four one two pairArity K eta I p pair S raw result memberRaw memberResult nil : Fin m}
    (bg : OrbitBackground Γ w z f j K b args)
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b bg.base j p S))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (h40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (hPair : Derives Γ (SyntaxNumeralSyntax.numeral 2 pairArity)) (emptyTable : Derives Γ (termList w z z b nil))
    (fixedP : Derives Γ (StructuralListFieldSyntax.field w T z p))
    (atEta : Derives Γ (StructuralListFieldSyntax.field w T one eta))
    (atI : Derives Γ (StructuralListFieldSyntax.field w T two I))
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 I eta) pair))
    (memberQuote : Derives Γ (PureQuotationSyntax.formula orbitMember w memberRaw))
    (memberQuery : Derives Γ (substituted w T args four j z b memberRaw memberResult))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G memberResult))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) w raw))
    (native : Derives Γ (substituted w pair S pairArity f z b raw result)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result) := by
  have h0 : Derives Γ (SyntaxNumeralSyntax.numeral 0 z) := hz
  have member := SyntaxNumerals.less zf 41 42 (by decide) _ _ h41 h42
  have top : Derives Γ (StructuralListFieldSyntax.field w S j p) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace member)) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have first : Derives Γ (StructuralListFieldSyntax.field w pair z I) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 w _ pair 0 z I hw forest h0)) (.eqRefl _)
  have second : Derives Γ (StructuralListFieldSyntax.field w pair one eta) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 w _ pair 1 one eta hw forest h1)) (.eqRefl _)
  have eqCode : Derives Γ (.equal memberResult result) := by
    refine ForcingAtomicMonoImages.compare_prefixed_queries zf membershipBoundSlot membershipFreeSlot _ _ returned_membership_template hw hz
      emptyTable hPair h42 h4 h41 ?_ quote memberQuote native memberQuery
    intro l Δ r table zf₁ move front tail
    have wt := of_eq (omega_rename _ r) (move hw)
    have compose {i k n : Nat} {D V : Fin m} (pre : Derives Γ (ForcingAtomicMonoImages.route i k w D V))
        (post : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r V) table)) :=
      ForcingAtomicMonoImages.route_compose zf₁ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
    constructor
    · intro i
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => Fin.elim0 u) k) i
      · exact compose (route_known_fields zf hw h0 h2 first atI) (front 2)
      · exact compose (route_known_fields zf hw h1 h1 second atEta) (front 1)
    · intro i
      refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
      · exact compose (route_known_fields zf hw h41 h0 top fixedP) (front 0)
      · have carrier := carrier_route zf hw h40 bg.carrier (bg.fields (33 : Fin 40))
        exact compose (ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf (40 : Fin 41) h41 h42 replace) carrier) (tail 33)
      · simp only [membershipFreeSlot, Fin.lastCases_castSucc]
        exact compose (ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf h.castSucc h41 h42 replace) (bg.fields h)) (tail h.castSucc)
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eqCode positive

/-- Replay η∈I at the source operands and valuation of the positive consequent.
    The compiler supplies the operand forest and the numeral used for its arity. -/
theorem OrbitMemberFields.at_compiled_query {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b base T args G four one two K eta I p names S ar x y C Q nil : Fin m}
    (slots : OrbitMemberFields Γ w z one two four base T p eta)
    (bound : Derives Γ (StructuralListFieldSyntax.field w base z I))
    (orbit : IndexQuery Γ orbitMember w z j b four T args G)
    (bg : OrbitBackground Γ w z f j K b args)
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b bg.base j p S))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (h40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (emptyTable : Derives Γ (termList w z z b nil))
    (compiled : Derives Γ (ForcingAtomicCode.compiled false ForcingTargetTheory.constructibleOrder w ar x y C))
    (xt : Derives Γ (SyntaxTermSyntax.term w ar z x)) (yt : Derives Γ (SyntaxTermSyntax.term w ar z y))
    (atEta : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w names S ar f z b x eta))
    (atI : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w names S ar f z b y I))
    (query : Derives Γ (substituted w names S ar f z b C Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let R := ForcingTargetTheory.constructibleOrder
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Q
  have run := ForcingAtomicMono.direct_from_compiled zf false R w ar f z b names S x y C Q hw hz h42 compiled xt yt query
  refine eliminate_objects zf 5 (fun r v => ForcingAtomicMono.directData false R (r w) (r ar) (r f) (r z) (r b)
    (r names) (r S) (r x) (r y) (r Q) v) run out ?_
  intro l Δ r v zf₁ move parts
  have wt := of_eq (omega_rename _ r) (move hw)
  have operand {u n : Fin m} (pr : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w names S ar f z b u n)) :=
    of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move pr)
  have etaEq := SyntaxCodedMixedTermUnique.unique zf₁ _ _ _ _ _ _ _ _ _ _ wt (.conjL (.conjR (.conjR parts))) (operand atEta)
  have boundEq := SyntaxCodedMixedTermUnique.unique zf₁ _ _ _ _ _ _ _ _ _ _ wt (.conjL (.conjR (.conjR (.conjR parts)))) (operand atI)
  have rest := Derives.conjR (.conjR (.conjR (.conjR parts)))
  have pair := ForcingAtomicMonoImages.pair_forest_subst (r w) (v 4) (r eta) (r I) (v 2) (v 3) etaEq boundEq (.conjL rest)
  have num {i : Nat} {n : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i n)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move pr)
  have field {i n : Fin m} (pr : Derives Γ (StructuralListFieldSyntax.field w T i n)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move pr)
  let q := orbit.map r move
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  exact returned_membership_on_pair zf₁ (bg.map r move)
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move replace)) wt
    (of_eq (empty_rename _ r) (move hz)) (num h42) (num h41) (num h40) (num slots.arity) (num h1) (num h2)
    (.conjL parts) (of_eq (termList_rename _ _ _ _ _ r) (move emptyTable))
    (field slots.condition) (field slots.witness) (slots.bound r zf₁ move (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move bound)))
    pair q.quote q.query q.positive
    (.conjL (.conjR parts)) (.conjR rest)

private theorem initial_bound_routes {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z D oldTable table p child nu idx one two three five six : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three)) (h5 : Derives Γ (SyntaxNumeralSyntax.numeral 5 five))
    (h6 : Derives Γ (SyntaxNumeralSyntax.numeral 6 six))
    (seed : ForcingCollectionSites.SeedPrefix Γ w D z one two p child nu idx)
    (tn : Derives Γ (.mem nu w)) (tableNat : Derives Γ (.mem oldTable w))
    (cell : Derives Γ (StructuralListSyntax.consCode w nu oldTable table))
    (fixed : Derives Γ (StructuralListFieldSyntax.field w oldTable z idx))
    (cond : Derives Γ (StructuralListFieldSyntax.field w oldTable one p))
    (name : Derives Γ (StructuralListFieldSyntax.field w oldTable five child))
    (i : Fin 4) : Derives Γ (ForcingAtomicMonoImages.route i.val (initialBoundSlot i).val w D table) := by
  have shift {j : Nat} {a b x : Fin m} (small : Derives Γ (SyntaxNumeralSyntax.numeral j a))
      (large : Derives Γ (SyntaxNumeralSyntax.numeral (j+1) b)) (read : Derives Γ (StructuralListFieldSyntax.field w oldTable a x)) :=
    Derives.impE (.conjR (StructuralListFieldCons.successor_iff zf _ _ _ _ _ _ x hw tn tableNat
      (SyntaxNumerals.range zf j _ _ hw small) (ForcingCompilerQuotation.numeral_successor zf j _ _ small large) cell)) read
  have h0 : Derives Γ (SyntaxNumeralSyntax.numeral 0 z) := hz
  have pRoute := route_known_fields zf hw h0 h2 seed.conditionAt (shift h1 h2 cond)
  have childRoute := route_known_fields zf hw h1 h6 seed.childAt (shift h5 h6 name)
  have nuRoute := route_known_fields zf hw h2 h0 seed.witnessAt
    (StructuralListFieldCons.zero_value zf _ _ _ _ _ hw tn tableNat cell hz)
  have indexRoute := route_known_fields zf hw h3 h1 (seed.indexAt three (ForcingCompilerQuotation.numeral_successor zf 2 _ _ h2 h3))
    (shift h0 h1 fixed)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => Fin.cases ?_ (fun v => Fin.elim0 v) t) k) j) i
  · exact pRoute
  · exact childRoute
  · exact nuRoute
  · exact indexRoute

/-- The three seed operands read on the actual fixed-index assignment before ν is inserted. -/
structure FixedIndexFields {m} (Γ : Context m) (w z T one five idx p child : Fin m) : Prop where
  first : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)
  fifth : Derives Γ (SyntaxNumeralSyntax.numeral 5 five)
  indexAt : Derives Γ (StructuralListFieldSyntax.field w T z idx)
  conditionAt : Derives Γ (StructuralListFieldSyntax.field w T one p)
  childAt : Derives Γ (StructuralListFieldSyntax.field w T five child)

theorem FixedIndexFields.map {m l} {Γ : Context m} {Δ : Context l} {w z T one five idx p child : Fin m}
    (v : FixedIndexFields Γ w z T one five idx p child) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    FixedIndexFields Δ (r w) (r z) (r T) (r one) (r five) (r idx) (r p) (r child) :=
  ⟨of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move v.first),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move v.fifth),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.indexAt),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.conditionAt),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.childAt)⟩

/-- The three new heads of the geometry table are p′, child and η.
The fixed index remains its fourth entry. -/
private theorem geometry_prefix {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z one two idx eta child p T te tc table : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (successor one z)) (h2 : Derives Γ (successor two one))
    (et : Derives Γ (.mem eta w)) (ct : Derives Γ (.mem child w)) (pt : Derives Γ (.mem p w))
    (tt : Derives Γ (.mem T w)) (fixed : Derives Γ (StructuralListFieldSyntax.field w T z idx))
    (ec : Derives Γ (StructuralListSyntax.consCode w eta T te)) (cc : Derives Γ (StructuralListSyntax.consCode w child te tc))
    (pc : Derives Γ (StructuralListSyntax.consCode w p tc table)) :
    ForcingCollectionSites.SeedPrefix Γ w table z one two p child eta idx := by
  have ext := (ZFContext.arithmetic zf).base.extensionality
  have zw := OmegaStructureAlgebra.zero_member _ _ ext hw hz
  have ow := OmegaStructureAlgebra.successor_member _ _ _ ext hw zw h1
  have tw := OmegaStructureAlgebra.successor_member _ _ _ ext hw ow h2
  have etable := StructuralConsCore.range zf _ _ _ _ hw ec
  have ctable := StructuralConsCore.range zf _ _ _ _ hw cc
  have etaAt := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw et tt ec hz
  have indexAt := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw et tt zw h1 ec fixed
  have childAt := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw ct etable cc hz
  have etaAtOne := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw ct etable zw h1 cc etaAt
  have indexAtTwo := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw ct etable ow h2 cc indexAt
  exact ⟨StructuralListFieldCons.zero_value zf _ _ _ _ _ hw pt ctable pc hz,
    StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pt ctable zw h1 pc childAt,
    StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pt ctable ow h2 pc etaAtOne,
    fun three h3 => StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pt ctable tw h3 pc indexAtTwo⟩

/-- The actual table extensions used to instantiate the entry geometry. -/
structure GeometryTables {m} (Γ : Context m) (w base eta child condition table : Fin m) where
  witnessTable : Fin m
  childTable : Fin m
  witnessCell : Derives Γ (StructuralListSyntax.consCode w eta base witnessTable)
  childCell : Derives Γ (StructuralListSyntax.consCode w child witnessTable childTable)
  conditionCell : Derives Γ (StructuralListSyntax.consCode w condition childTable table)

set_option maxHeartbeats 1000000 in
/-- Specialize the source's returned geometry on this seed and replay its
positive guard at the actual antecedent. The continuation gets the two
positive queries for p′≤q and p′ forcing x equal to the chosen child. -/
theorem at_returned_seed_geometry_tables {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b seedTable L R G T S a one two three idx eta child p nil k nine ten twelve xTerm : Fin l}
    (parts : ForcingCollectionSeeds.ReturnedParts row Δ r b seedTable L R G)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (geometry : IndexQuery Δ indexGeometry (r w) (r z) (r j) b a T S G)
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b S)
    (free : Derives Δ (.equal parts.queries.guardFree.direct bg.base))
    (seedFields : ForcingCollectionSites.SeedPrefix Δ (r w) seedTable (r z) one two p child eta idx)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (typed : Derives Δ (formulaCode (r w) G (r z) b))
    (hNil : Derives Δ (termList (r w) (r z) (r z) b nil)) (h40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 k))
    (h41 : Derives Δ (SyntaxNumeralSyntax.numeral 41 (r j))) (h42 : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three)) (arity : Derives Δ (SyntaxNumeralSyntax.numeral 11 a))
    (he : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b eta)) (hc : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b child))
    (hp : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b p)) (fixed : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) idx))
    (h9 : Derives Δ (SyntaxNumeralSyntax.numeral 9 nine)) (h10 : Derives Δ (SyntaxNumeralSyntax.numeral 10 ten))
    (h12 : Derives Δ (SyntaxNumeralSyntax.numeral 12 twelve)) (xAtBase : Derives Δ (StructuralListFieldSyntax.field (r w) T nine xTerm))
    (out : Formula l) (use : ∀ {d} {Θ : Context d} (e : Fin l → Fin d) (table width : Fin d), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename e)) →
      Derives Θ (SyntaxNumeralSyntax.numeral 14 width) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e (r z)) (e p)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e one) (e child)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e twelve) (e xTerm)) →
      IndexQuery Θ indexBelow (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      IndexQuery Θ indexEquality (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      GeometryTables Θ (e (r w)) (e T) (e eta) (e child) (e p) table → Derives Θ (out.rename e)) : Derives Δ out := by
  have prefix_ := parts.queries.guard_prefix zf move hz h1 h2 seedFields
  refine at_index_geometry zf hw hz typed he hc hp geometry out ?_
  intro d Θ s a₁ a₂ te tc zf₁ lift first second ec cc clause
  have wt := of_eq (omega_rename _ s) (lift hw)
  have zt := of_eq (empty_rename _ s) (lift hz)
  have num {n : Nat} {x : Fin l} (hn : Derives Δ (SyntaxNumeralSyntax.numeral n x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift hn)
  have h0 : Derives Δ (SyntaxNumeralSyntax.numeral 0 (r z)) := hz
  have succ₁ := ForcingCompilerQuotation.numeral_successor zf 0 _ _ h0 h1
  have succ₂ := ForcingCompilerQuotation.numeral_successor zf 1 _ _ h1 h2
  have succ₃ := ForcingCompilerQuotation.numeral_successor zf 2 _ _ h2 h3
  have baseList := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ geometry.query))
  have tt : Derives Δ (.mem T (r w)) := .conjL (.conjL (.conjR (.conjR baseList)))
  have field {U i x : Fin l} (v : Derives Δ (StructuralListFieldSyntax.field (r w) U i x)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift v)
  have inputs := geometry_prefix zf₁ wt zt (of_eq (successor_rename _ _ s) (lift succ₁))
    (of_eq (successor_rename _ _ s) (lift succ₂)) (lift (SyntaxTerms.range zf _ _ _ _ hw he))
    (lift (SyntaxTerms.range zf _ _ _ _ hw hc)) clause.termNat (lift tt) (field fixed) ec cc clause.cons
  have pushSlot {i j h A B : Fin d} (ih : Derives Θ (.mem i (s (r w)))) (next : Derives Θ (successor j i))
      (ht : Derives Θ (.mem h (s (r w)))) (nat : Derives Θ (.mem A (s (r w))))
      (cell : Derives Θ (StructuralListSyntax.consCode (s (r w)) h A B)) (read : Derives Θ (StructuralListFieldSyntax.field (s (r w)) A i (s xTerm))) :=
    StructuralListFieldCons.successor_backward zf₁ _ _ _ _ _ _ _ wt ht nat ih next cell read
  have afterEta := pushSlot (lift (SyntaxNumerals.range zf 9 _ _ hw h9)) (ForcingCompilerQuotation.numeral_successor zf₁ 9 _ _ (num h9) (num h10))
    (lift (SyntaxTerms.range zf _ _ _ _ hw he)) (lift tt) ec (field xAtBase)
  have afterChild := pushSlot (lift (SyntaxNumerals.range zf 10 _ _ hw h10)) (ForcingCompilerQuotation.numeral_successor zf₁ 10 _ _ (num h10) (num arity))
    (lift (SyntaxTerms.range zf _ _ _ _ hw hc)) (StructuralConsCore.range zf₁ _ _ _ _ wt ec) cc afterEta
  have xAt := pushSlot (lift (SyntaxNumerals.range zf 11 _ _ hw arity)) (ForcingCompilerQuotation.numeral_successor zf₁ 11 _ _ (num arity) (num h12))
    clause.termNat clause.sourceTableNat clause.cons afterChild
  have routes (i : Fin 4) : Derives Θ (ForcingAtomicMonoImages.route i.val (returnedBoundSlot i).val (s (r w))
      (s parts.queries.guardBound.direct) clause.table) := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => Fin.cases ?_ (fun u => Fin.elim0 u) t) k) j) i
    · exact route_known_fields zf₁ wt (num h0) (num h0) (field prefix_.conditionAt) inputs.conditionAt
    · exact route_known_fields zf₁ wt (num h1) (num h1) (field prefix_.childAt) inputs.childAt
    · exact route_known_fields zf₁ wt (num h2) (num h2) (field prefix_.witnessAt) inputs.witnessAt
    · exact route_known_fields zf₁ wt (num h3) (num h3) (field (prefix_.indexAt three succ₃))
        (inputs.indexAt (s three) (of_eq (successor_rename _ _ s) (lift succ₃)))
  let H := ForcingTargetTheory.constructibleNameDomain
  have ar := SyntaxNumeralSyntax.intro_succ 13 _ _ (SyntaxNumeralSyntax.intro_succ 12 _ _
    (SyntaxNumeralSyntax.intro_succ 11 _ _ (num arity) first) second) clause.succ_
  have same := ForcingAtomicMonoImages.compare_routed_queries zf₁ returnedBoundSlot initialFreeSlot
    (ForcingCollectionSeeds.guardQuote H) indexGuard returned_index_quote wt zt (of_eq (termList_rename _ _ _ _ _ s) (lift hNil))
    (num (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.fourCode))) (num h42) ar (num h41) routes
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (lift (bg.guard_routes zf hw h40 free i)))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift parts.guardQuoted)) clause.left
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift parts.queries.guardAt)) (.conjL (.conjR clause.parts))
  have admitted := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same)
    (of_eq (implication_rename _ _ _ _ _ _ s) (lift parts.guardProof))
  refine clause.with_guarded_pair zf₁ wt zt (of_eq (formulaCode_rename _ _ _ _ s) (lift typed)) admitted (out.rename s) ?_
  intro n Ξ t x y X Y zf₂ step left right pair below equal
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) (t clause.table) (t clause.next) zf₂
    (fun h => of_eq (rename_comp _ s t) (step (lift h)))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (step ar))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (step inputs.conditionAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (step inputs.childAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (step xAt))
    ⟨x, X, left, .conjL (.conjR pair), below⟩ ⟨y, Y, right, .conjR (.conjR pair), equal⟩
    ⟨t te, t tc, of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step ec),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step cc),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step clause.cons)⟩)

theorem at_returned_seed_geometry {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b seedTable L R G T S a one two three idx eta child p nil k nine ten twelve xTerm : Fin l}
    (parts : ForcingCollectionSeeds.ReturnedParts row Δ r b seedTable L R G)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (geometry : IndexQuery Δ indexGeometry (r w) (r z) (r j) b a T S G)
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b S)
    (free : Derives Δ (.equal parts.queries.guardFree.direct bg.base))
    (seedFields : ForcingCollectionSites.SeedPrefix Δ (r w) seedTable (r z) one two p child eta idx)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (typed : Derives Δ (formulaCode (r w) G (r z) b))
    (hNil : Derives Δ (termList (r w) (r z) (r z) b nil)) (h40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 k))
    (h41 : Derives Δ (SyntaxNumeralSyntax.numeral 41 (r j))) (h42 : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three)) (arity : Derives Δ (SyntaxNumeralSyntax.numeral 11 a))
    (he : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b eta)) (hc : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b child))
    (hp : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b p)) (fixed : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) idx))
    (h9 : Derives Δ (SyntaxNumeralSyntax.numeral 9 nine)) (h10 : Derives Δ (SyntaxNumeralSyntax.numeral 10 ten))
    (h12 : Derives Δ (SyntaxNumeralSyntax.numeral 12 twelve)) (xAtBase : Derives Δ (StructuralListFieldSyntax.field (r w) T nine xTerm))
    (out : Formula l) (use : ∀ {d} {Θ : Context d} (e : Fin l → Fin d) (table width : Fin d), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename e)) →
      Derives Θ (SyntaxNumeralSyntax.numeral 14 width) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e (r z)) (e p)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e one) (e child)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e twelve) (e xTerm)) →
      IndexQuery Θ indexBelow (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      IndexQuery Θ indexEquality (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      Derives Θ (out.rename e)) : Derives Δ out := by
  refine at_returned_seed_geometry_tables (row := row) parts zf move geometry bg free seedFields hw hz typed hNil h40 h41 h42
    h1 h2 h3 arity he hc hp fixed h9 h10 h12 xAtBase out ?_
  intro d Θ e table width fresh carry ar pAt childAt xAt below equal _
  exact use e table width fresh carry ar pAt childAt xAt below equal

/-- Apply the selected entry's proof directly to a ground seed query. The
background obtained from the parent supplies all forty-two free fields. -/
def InitialSeedGuard {m} (Γ : Context m) (w z b size S G nu one p child idx : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ {f four K nil D free raw result two three six : Fin l},
    ∀ bg : OrbitBackground Δ (r w) (r z) f (r size) K (r b) (r S),
    Derives Δ (.equal free bg.base) → Derives Δ (SyntaxNumeralSyntax.numeral 40 K) →
    Derives Δ (SyntaxNumeralSyntax.numeral 42 f) → Derives Δ (SyntaxNumeralSyntax.numeral 4 four) →
    Derives Δ (termList (r w) (r z) (r z) (r b) nil) →
    Derives Δ (SyntaxNumeralSyntax.numeral 2 two) →
    Derives Δ (SyntaxNumeralSyntax.numeral 3 three) →
    Derives Δ (SyntaxNumeralSyntax.numeral 6 six) →
    ForcingCollectionSites.SeedPrefix Δ (r w) D (r z) (r one) two (r p) (r child) (r nu) (r idx) →
    Derives Δ (PureQuotationSyntax.formula (ForcingCollectionSeeds.guardQuote ForcingTargetTheory.constructibleNameDomain) (r w) raw) →
    Derives Δ (substituted (r w) D free four f (r z) (r b) raw result) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result)

theorem initial_guard_on_seed {m} {Γ : Context m} {w z b size next oldTable table S G nu raw result one five idx p child : Fin m}
    (fields : FixedIndexFields Γ w z oldTable one five idx p child)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 12 next)) (sizeAt : Derives Γ (SyntaxNumeralSyntax.numeral 41 size))
    (quote : Derives Γ (PureQuotationSyntax.formula initialIndexGuard w raw))
    (actual : Derives Γ (substituted w table S next size z b raw result))
    (tn : Derives Γ (.mem nu w)) (oldNat : Derives Γ (.mem oldTable w))
    (cell : Derives Γ (StructuralListSyntax.consCode w nu oldTable table))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result)) :
    InitialSeedGuard Γ w z b size S G nu one p child idx := by
  intro l Δ r zf move f four K nil D free small L two three six bg same n40 n42 n4 nilAt h2 h3 h6 prefix_ smallQuote leaf
  have read := fields.map r move
  have wt := of_eq (omega_rename _ r) (move hw)
  have equal := initial_guard_query_eq zf wt (of_eq (empty_rename _ r) (move hz)) nilAt n4 n42
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move sizeAt)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move arity))
    (initial_bound_routes zf wt (of_eq (empty_rename _ r) (move hz)) read.first h2 h3 read.fifth h6 prefix_ (move tn) (move oldNat)
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cell)) read.indexAt read.conditionAt read.childAt) (bg.guard_routes zf wt n40 same) smallQuote leaf
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move actual))
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ equal
    (of_eq (implication_rename _ _ _ _ _ _ r) (move positive))

/-- Supply both positive proofs requested by the valid-index membership
equation at this seed, using the projection already computed for its matrix. -/
theorem prove_initial_seed {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count second sc}
    {b T L R one two condition child witness index : Fin l}
    (seed : ForcingCollectionSeeds.AtSeed row Δ r b T L R one two condition child witness index)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    {a lawTable nil pred copy lawG D childTable g : Fin l}
    (v : ForcingCollectionFamilyOpening.FamilyIndex Δ (r w) (r z) b a lawTable nil pred copy lawG index 3 pointEquation)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) b g D)
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) g))
    (validSize : Derives Δ (successor (r (row.gs 3)) v.next))
    (firstCell : Derives Δ (StructuralListSyntax.consCode (r w) witness v.table D))
    (childCell : Derives Δ (StructuralListSyntax.consCode (r w) child col.direct childTable))
    (condCell : Derives Δ (StructuralListSyntax.consCode (r w) condition childTable T))
    (K A S Q G old parent : Fin l) {k args three six : Fin l}
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b args)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hj : Derives Δ (.mem (r j) (r f)))
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (ha : Derives Δ (.mem a (r w))) (wn : Derives Δ (.mem witness (r w)))
    (cn : Derives Δ (.mem child (r w))) (pn : Derives Δ (.mem condition (r w)))
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) a lawTable bg.base)
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent bg.base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (len : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    {params compactChild srcParent srcChild parentName : Fin l}
    (compactPair : ForcingCollectionFields.Pair Δ (r w) child witness params compactChild K)
    (sourcePair : ForcingCollectionFields.Pair Δ (r w) child witness srcParent srcChild A)
    (parentCell : Derives Δ (StructuralListSyntax.consCode (r w) parentName params srcParent))
    (parentNat : Derives Δ (.mem parentName (r w))) (oneSucc : Derives Δ (successor one (r z)))
    (lawParams : LawParameters Δ (r w) (r count) a params lawTable)
    (source : Derives Δ (substituted (r w) A S (r (sc 2)) (r f) (r z) b (r first) Q))
    (positive : Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G Q))
    (ready : InitialSeedGuard Δ (r w) (r z) b (r j) args G witness one condition child index)
    (h40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 k)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three)) (h6 : Derives Δ (SyntaxNumeralSyntax.numeral 6 six))
    (emptyTable : Derives Δ (termList (r w) (r z) (r z) b nil)) :
    Derives Δ ((implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G L).conj
      (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G R)) := by
  refine with_initial_matrix seed zf (OriginalAxiomCodeTest.test false) move compare v col site validSize firstCell childCell condCell
    K A S Q G old parent bg.base hw hz arity hj hc chain ha wn cn pn atLaw ground runtime len compactPair sourcePair
    parentCell parentNat oneSucc lawParams source positive ?_
  intro same
  exact ready id zf (fun h => of_eq (Reverse.source_rename_id _).symm h) bg same h40 arity
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.fourCode)) emptyTable h2 h3 h6
    seed.guardFields (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move row.quoted)) seed.queries.guardAt

theorem returned_guard_table {m l} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big parent familyTable sourceTerms familyRaw body familyQ familyG graph : Fin l}
    (η : ForcingCollectionFamilyOpening.PositiveOpening Δ (r w) (r z) av big parent familyTable sourceTerms
      familyRaw body familyQ familyG)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope graph (η.outputs 7))
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) graph))
    {n₂ n₃ V raw Q G₀ : Fin l}
    (seed : ForcingCollectionFamilyOpening.ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) n₂ n₃
      η.scope col.direct V raw Q G₀)
    {width i S : Fin l}
    (bg : OrbitBackground Δ (r w) (r z) (r f) width i seed.condition.scope S)
    (zf : ZFContext.Evidence Δ) (moveRow : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    {parentBase lawArity lawTable index : Fin l}
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) lawArity lawTable parentBase)
    (indexStep : Derives Δ (successor av lawArity)) (lawNat : Derives Δ (.mem lawArity (r w)))
    (indexNat : Derives Δ (.mem index (r w))) (tableNat : Derives Δ (.mem lawTable (r w)))
    (indexCell : Derives Δ (StructuralListSyntax.consCode (r w) index lawTable familyTable))
    (changes : ReturnedBackground Δ (r w) (r z) (r f) parent η.scope seed.child.scope seed.condition.scope
      (η.images 2) (η.images 3) (seed.child.images 2) (seed.child.images 3)
      (seed.condition.images 2) (seed.condition.images 3) parentBase bg.base)
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    : Derives Δ (.equal (show ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
        seed.left seed.right seed.condition.guard.localGuard from seed.parts).queries.guardFree.direct bg.base) := by
  let v : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
    seed.left seed.right seed.condition.guard.localGuard := seed.parts
  have base := Derives.conjL seed.condition.opened
  have hw := Derives.conjL base
  have next := Derives.conjL (.conjR (.conjR chain))
  have last := Derives.conjR (.conjR (.conjR chain))
  have nextNat {x y : Fin l} (nat : Derives Δ (.mem x (r w))) (inc : Derives Δ (successor y x)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw nat inc
  have hScope := nextNat (nextNat hc (.conjL chain)) (.conjL (.conjR chain))
  have atFamily : BackgroundInterval Δ (r w) (r (sc 2)) av familyTable parentBase :=
    atLaw.prefixed hw hScope lawNat next indexStep indexNat tableNat indexCell
  have atEta : BackgroundInterval Δ (r w) (r (sc 3)) big (η.outputs 7) changes.afterEta :=
    atFamily.opened η changes.eta zf free (nextNat hScope next) last
  have start : BackgroundInterval Δ (r w) (r (sc 1)) (r (row.gs 1)) col.direct changes.afterEta :=
    atEta.second_site (sc := r ∘ sc) (gs := r ∘ row.gs) col site hw hc (moveRow row.countNat) free
      (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (moveRow row.parameters)) chain
      (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (moveRow row.chain))
  have middle : BackgroundInterval Δ (r w) (r (sc 2)) n₂ (seed.child.outputs 7) changes.afterChild :=
    start.opened seed.child changes.child zf free hScope next
  have atEnd : BackgroundInterval Δ (r w) (r (sc 3)) n₃ (seed.condition.outputs 7) bg.base :=
    middle.opened seed.condition changes.condition zf free
      (OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw hScope next) last
  exact atEnd.projected_table zf (row.guard.map r moveRow) v.queries.guardFree hw free
    (.conjR (.conjL (.conjR (.conjR bg.typed))))

/-- Raise the entry's geometry through the actual η, child and condition
openings. The index is followed across the same three maps as the seed,
and the guard table is recovered from the original family-law projection. -/
theorem with_family_geometry {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big b familyTable args raw body Q G g : Fin l}
    (η : ForcingCollectionFamilyOpening.PositiveOpening Δ (r w) (r z) av big b familyTable args raw body Q G)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope g (η.outputs 7))
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) g))
    {n₂ n₃ V seedRaw seedQ : Fin l}
    (seed : ForcingCollectionFamilyOpening.ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) n₂ n₃
      η.scope col.direct V seedRaw seedQ η.guard.localGuard)
    {a T S k lawArity lawTable index movedIdx one two three child witness nil nine ten twelve X movedX : Fin l}
    (geometry : IndexQuery Δ indexGeometry (r w) (r z) (r j) b a T S G)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b S)
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) lawArity lawTable bg.base)
    (sizeStep : Derives Δ (successor av lawArity)) (lawNat : Derives Δ (.mem lawArity (r w)))
    (ixNat : Derives Δ (.mem index (r w))) (lawTableNat : Derives Δ (.mem lawTable (r w)))
    (cell : Derives Δ (StructuralListSyntax.consCode (r w) index lawTable familyTable))
    (countNat : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three)) (h40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 k))
    (h41 : Derives Δ (SyntaxNumeralSyntax.numeral 41 (r j))) (h42 : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 11 a)) (fixed : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) index))
    (emptyTable : Derives Δ (termList (r w) (r z) (r z) seed.condition.scope nil))
    (witnessType : Derives Δ (SyntaxTermSyntax.term (r w) (r z) seed.condition.scope witness))
    (childType : Derives Δ (SyntaxTermSyntax.term (r w) (r z) seed.condition.scope child))
    (seedFields : ForcingCollectionSites.SeedPrefix Δ (r w) (seed.condition.outputs 7) (r z) one two seed.condition.term child witness movedIdx)
    (indexTrace : Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) b η.scope seed.child.scope seed.condition.scope
      (η.images 2) (η.images 3) (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) index movedIdx))
    (h9 : Derives Δ (SyntaxNumeralSyntax.numeral 9 nine)) (h10 : Derives Δ (SyntaxNumeralSyntax.numeral 10 ten))
    (h12 : Derives Δ (SyntaxNumeralSyntax.numeral 12 twelve)) (xAt : Derives Δ (StructuralListFieldSyntax.field (r w) T nine X))
    (xTrace : Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) b η.scope seed.child.scope seed.condition.scope
      (η.images 2) (η.images 3) (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) X movedX))
    (out : Formula l) (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (table params width : Fin n), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      OrbitBackground Θ (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s k) (s seed.condition.scope) params →
      Derives Θ (SyntaxNumeralSyntax.numeral 14 width) →
      Derives Θ (StructuralListFieldSyntax.field (s (r w)) table (s (r z)) (s seed.condition.term)) →
      Derives Θ (StructuralListFieldSyntax.field (s (r w)) table (s one) (s child)) →
      Derives Θ (StructuralListFieldSyntax.field (s (r w)) table (s twelve) (s movedX)) →
      IndexQuery Θ indexBelow (s (r w)) (s (r z)) (s (r j)) (s seed.condition.scope) width table params (s seed.condition.guard.localGuard) →
      IndexQuery Θ indexEquality (s (r w)) (s (r z)) (s (r j)) (s seed.condition.scope) width table params (s seed.condition.guard.localGuard) →
      Derives Θ (out.rename s)) : Derives Δ out := by
  have base := Derives.conjL seed.condition.opened
  have hw := Derives.conjL base
  have hz : Derives Δ (SyntaxNumeralSyntax.numeral 0 (r z)) := .conjL (.conjR base)
  have pt := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  refine IndexQuery.with_returned_openings geometry zf η seed bg h42 h41 out ?_
  intro n Θ s terms params zf₁ lift raised finalBg changes fixedAt _
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  let parts : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
      seed.left seed.right seed.condition.guard.localGuard := seed.parts
  let v : ForcingCollectionFamilyOpening.ReturnedSeed Θ row.leafEvidence e (e w) (e z) (e (row.gs 1)) (s n₂) (s n₃)
      (s η.scope) (s col.direct) (s V) (s seedRaw) (s seedQ) (s η.guard.localGuard) :=
    ⟨s seed.inner, s seed.both, seed.child.map s lift, seed.condition.map s lift, s seed.left, s seed.right, parts.map s lift⟩
  have law : BackgroundInterval Θ (e w) (e (sc 1)) (s lawArity) (s lawTable) (s bg.base) := by
    intro k Ξ t i h x zf₂ step
    exact atLaw (t ∘ s) i h x zf₂ (fun p => of_eq (rename_comp _ s t) (step (lift p)))
  have num {i : Nat} {x : Fin l} (h : Derives Δ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift h)
  have same := returned_guard_table (r := e) (row := row) (η.map s lift) (col.map s lift)
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ s) (lift site)) v finalBg zf₁ keep (num h42) law
    (of_eq (successor_rename _ _ s) (lift sizeStep)) (lift lawNat) (lift ixNat) (lift lawTableNat)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (lift cell)) changes (lift countNat)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ s) (lift chain))
  have trace_ := lift indexTrace
  have tx := lift xTrace
  simp only [ForcingCollectionFamilyOpening.renamedThroughFamily, Formula.rename, SyntaxRenameTermSyntax.renamed_rename,
    ForcingCollectionFamilyOpening.renamedThroughSeed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc] at trace_ tx
  have idxRead := fixedAt (e z) (s index) (s movedIdx) (lift (SyntaxNumerals.less zf 0 11 (by decide) _ _ hz arity))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift fixed)) trace_
  have xRead := fixedAt (s nine) (s X) (s movedX) (lift (SyntaxNumerals.less zf 9 11 (by decide) _ _ h9 arity))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift xAt)) tx
  have f3 := seedFields.indexAt three (ForcingCompilerQuotation.numeral_successor zf 2 _ _ h2 h3)
  have field {i x : Fin l} (h : Derives Δ (StructuralListFieldSyntax.field (r w) (seed.condition.outputs 7) i x)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift h)
  have coords : ForcingCollectionSites.SeedPrefix Θ (e w) (s (seed.condition.outputs 7)) (e z) (s one) (s two)
      (s seed.condition.term) (s child) (s witness) (s movedIdx) := by
    refine ⟨field seedFields.conditionAt, field seedFields.childAt, field seedFields.witnessAt, ?_⟩
    intro i hi
    have eq := SyntaxNumerals.unique zf₁ 3 _ _ (SyntaxNumeralSyntax.intro_succ 2 _ _ (num h2) hi) (num h3)
    exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (eq_symm eq) (field f3)
  have tm {x : Fin l} (h : Derives Δ (SyntaxTermSyntax.term (r w) (r z) seed.condition.scope x)) :=
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (lift h)
  refine at_returned_seed_geometry (row := row) (r := e) (parts.map s lift) zf₁ keep raised finalBg same coords
    (of_eq (omega_rename _ s) (lift hw)) (num hz) (of_eq (formulaCode_rename _ _ _ _ s) (lift seed.condition.guard.typed))
    (of_eq (termList_rename _ _ _ _ _ s) (lift emptyTable)) (num h40) (num h41) (num h42) (num h1) (num h2) (num h3)
    (num arity) (tm witnessType) (tm childType) (tm pt) idxRead (num h9) (num h10) (num h12) xRead (out.rename s) ?_
  intro d Ξ t table width zf₂ step h14 pAt childAt xAtFinal below equal
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) table (t params) width zf₂
    (fun h => of_eq (rename_comp _ s t) (step (lift h))) (finalBg.map t step) h14 pAt childAt xAtFinal below equal)

set_option maxHeartbeats 800000 in
/-- At the actual returned condition the orbit supplies positive forced η∈I.
    Both the η and p tests are discharged using the returned seed's positive guard. -/
theorem OrbitCover.with_seed_membership {m l} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big parent familyTable sourceTerms familyRaw body familyQ familyG graph : Fin l}
    (η : ForcingCollectionFamilyOpening.PositiveOpening Δ (r w) (r z) av big parent familyTable sourceTerms
      familyRaw body familyQ familyG)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope graph (η.outputs 7))
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) graph))
    {n₂ n₃ V raw Q G₀ : Fin l}
    (seed : ForcingCollectionFamilyOpening.ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) n₂ n₃
      η.scope col.direct V raw Q G₀)
    {ar C M N atom two sym ib jf ub uf : Fin l}
    (member : ForcingCollectionFamilyOpening.RaisedMember Δ (r w) (r z) ar C seed.child.scope seed.condition.scope M N atom
      seed.condition.guard.localGuard two sym ib jf ub uf)
    {width a T S one i k : Fin l}
    (cover : OrbitCover Δ (r w) (r z) width seed.condition.scope a T S seed.condition.guard.localGuard)
    (zf : ZFContext.Evidence Δ) (moveRow : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hj : Derives Δ (SyntaxNumeralSyntax.numeral 41 width))
    (w1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (w2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 2 a)) (symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym))
    (n40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 i)) (n33 : Derives Δ (SyntaxNumeralSyntax.numeral 33 k))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) (seed.condition.outputs 7) two member.eta))
    (familyAt : Derives Δ (StructuralListFieldSyntax.field (r w) T one member.family))
    (bg : OrbitBackground Δ (r w) (r z) (r f) width i seed.condition.scope S)
    {parentBase lawArity lawTable index : Fin l}
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) lawArity lawTable parentBase)
    (indexStep : Derives Δ (successor av lawArity)) (lawNat : Derives Δ (.mem lawArity (r w)))
    (indexNat : Derives Δ (.mem index (r w))) (tableNat : Derives Δ (.mem lawTable (r w)))
    (indexCell : Derives Δ (StructuralListSyntax.consCode (r w) index lawTable familyTable))
    (changes : ReturnedBackground Δ (r w) (r z) (r f) parent η.scope seed.child.scope seed.condition.scope
      (η.images 2) (η.images 3) (seed.child.images 2) (seed.child.images 3)
      (seed.condition.images 2) (seed.condition.images 3) parentBase bg.base)
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (out : Formula l) (use : ∀ {d} {Θ : Context d} (s : Fin l → Fin d) (etaTable table size code result : Fin d),
      ZFContext.Evidence Θ → (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      Derives Θ (PureQuotationSyntax.formula orbitMember (s (r w)) code) →
      Derives Θ (substituted (s (r w)) table (s S) size (s width) (s (r z)) (s seed.condition.scope) code result) →
      Derives Θ (implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z)) (s seed.condition.scope)
        (s seed.condition.guard.localGuard) result) →
      Derives Θ (StructuralListSyntax.consCode (s (r w)) (s member.eta) (s T) etaTable) →
      Derives Θ (StructuralListSyntax.consCode (s (r w)) (s seed.condition.term) etaTable table) →
      OrbitMemberFields Θ (s (r w)) (s (r z)) (s one) (s two) size (s T) table (s seed.condition.term) (s member.eta) →
      Derives Θ (.equal (s (show ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
        seed.left seed.right seed.condition.guard.localGuard from seed.parts).queries.guardFree.direct) (s bg.base)) →
      Derives Θ (out.rename s)) : Derives Δ out := by
  let v : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
    seed.left seed.right seed.condition.guard.localGuard := seed.parts
  have base := Derives.conjL seed.condition.opened
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have hG := seed.condition.guard.typed
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member.query)
  have etaTerm := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL lists) (.conjL member.etaAt) (.conjR member.etaAt)
  have orbitTerms := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ cover.query))
  have baseNat : Derives Δ (.mem T (r w)) := .conjL (.conjL (.conjR (.conjR orbitTerms)))
  have guardTable := returned_guard_table (r := r) (row := row) η col site seed bg zf moveRow free atLaw indexStep lawNat indexNat
    tableNat indexCell changes hc chain
  have onGuard (x : Fin 42) (y : Nat) (route : Derives Δ (ForcingAtomicMonoImages.route x.val y (r w) bg.base S)) :
      Derives Δ (ForcingAtomicMonoImages.route x.val y (r w) v.queries.guardFree.direct S) :=
    route_from_equal_table guardTable route
  have carrier := onGuard (40 : Fin 42) 33 (carrier_route zf hw n40 bg.carrier (bg.fields (33 : Fin 40)))
  have four := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (moveRow row.fourCode)
  have inside := SyntaxNumerals.less zf 0 4 (by decide) _ _ hz four
  have idMap := (row.guard.map r moveRow).identityGraph
  have selected := ForcingSchemaSeparation.projected_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.queries.guardBound.data
    (.impE (.conjR (SyntaxIdentityGraph.edge_iff _ _ (r z) (r z) idMap)) (.conjI inside (.eqRefl _))) (seed.condition.head_field zf)
  refine cover.at_returned_member v member zf hw hz four free hj w1 w2 arity symbol hG ht etaAt familyAt
    (fun u => onGuard u.castSucc.castSucc u.val (bg.fields u)) out ?_
  intro d Θ s next table zf₁ move succ_ etaCell c
  have wt := of_eq (omega_rename _ s) (move hw)
  have zt := of_eq (empty_rename _ s) (move hz)
  have gt := of_eq (formulaCode_rename _ _ _ _ s) (move hG)
  have admitted := c.admit_returned_condition (row := row) (r := s ∘ r) (v.map s move) zf₁ wt zt gt
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n40))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n33)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move selected))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (move carrier))
  refine c.with_membership zf₁ wt zt gt admitted (out.rename s) ?_
  intro d₂ Ω t code result zf₂ lift quote query positive
  have pass {P : Formula l} (pr : Derives Δ P) := of_eq (rename_comp P s t) (lift (move pr))
  let e := t ∘ s
  have ec := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (lift etaCell)
  have pc := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (lift c.cons)
  have num {i : Nat} {n : Fin l} (pr : Derives Δ (SyntaxNumeralSyntax.numeral i n)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass pr)
  have three := SyntaxNumeralSyntax.intro_succ 2 _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move arity)) succ_
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (lift (SyntaxNumeralSyntax.intro_succ 3 _ _ three c.succ_))
  exact of_eq (rename_comp out s t).symm (use e (t table) (t c.table) (t c.next) code result zf₂ pass quote query positive ec pc
    (orbit_member_fields zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) (num w1) (num w2) size
      (pass baseNat) (pass (SyntaxTerms.range zf _ _ _ _ hw etaTerm)) (lift c.termNat) ec pc) (pass guardTable))

set_option maxHeartbeats 800000 in
/-- Specialize the orbit at the actual returned family member. The shared Y is
    followed through all three openings on the same run as the guard and matrix. -/
theorem OrbitCover.with_family_seed {m l} {Γ : Context m} {Δ : Context l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big parent familyTable sourceTerms familyRaw body familyQ familyG graph : Fin l}
    (η : ForcingCollectionFamilyOpening.PositiveOpening Δ (r w) (r z) av big parent familyTable sourceTerms
      familyRaw body familyQ familyG)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope graph (η.outputs 7))
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) graph))
    {n₂ n₃ V raw Q : Fin l}
    (seed : ForcingCollectionFamilyOpening.ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) n₂ n₃
      η.scope col.direct V raw Q η.guard.localGuard)
    {ar C M N atom two sym ib jf ub uf : Fin l}
    (member : ForcingCollectionFamilyOpening.RaisedMember Δ (r w) (r z) ar C seed.child.scope seed.condition.scope M N atom
      seed.condition.guard.localGuard two sym ib jf ub uf)
    {width a T S one i k Y lawTable I : Fin l}
    (cover : OrbitCover Δ (r w) (r z) width parent a T S familyG)
    (zf : ZFContext.Evidence Δ) (moveRow : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (hj : Derives Δ (SyntaxNumeralSyntax.numeral 41 width))
    (w1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (w2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral 2 a)) (symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym))
    (n40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 i)) (n33 : Derives Δ (SyntaxNumeralSyntax.numeral 33 k))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) (seed.condition.outputs 7) two member.eta))
    (familyFields : Derives Δ ((StructuralListFieldSyntax.field (r w) lawTable (r z) Y).conj
      (StructuralListFieldSyntax.field (r w) T one Y)))
    (boundHead : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) I))
    (origin : Derives Δ (ForcingCollectionFamilyOpening.renamedThroughFamily (r w) (r z) parent η.scope
      seed.child.scope seed.condition.scope (η.images 2) (η.images 3) (seed.child.images 2) (seed.child.images 3)
      (seed.condition.images 2) (seed.condition.images 3) Y member.family))
    (bg : OrbitBackground Δ (r w) (r z) (r f) width i parent S)
    {lawArity index : Fin l}
    (atLaw : BackgroundInterval Δ (r w) (r (sc 1)) lawArity lawTable bg.base)
    (indexStep : Derives Δ (successor av lawArity)) (lawNat : Derives Δ (.mem lawArity (r w)))
    (indexNat : Derives Δ (.mem index (r w))) (tableNat : Derives Δ (.mem lawTable (r w)))
    (indexCell : Derives Δ (StructuralListSyntax.consCode (r w) index lawTable familyTable))
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (out : Formula l) (use : ∀ {d} {Θ : Context d} (s : Fin l → Fin d) (orbitTable params etaTable table size code result boundTerm : Fin d),
      ZFContext.Evidence Θ → (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      Derives Θ (PureQuotationSyntax.formula orbitMember (s (r w)) code) →
      Derives Θ (substituted (s (r w)) table params size (s width) (s (r z)) (s seed.condition.scope) code result) →
      Derives Θ (implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z)) (s seed.condition.scope)
        (s seed.condition.guard.localGuard) result) →
      Derives Θ (StructuralListSyntax.consCode (s (r w)) (s member.eta) orbitTable etaTable) →
      Derives Θ (StructuralListSyntax.consCode (s (r w)) (s seed.condition.term) etaTable table) →
      OrbitMemberFields Θ (s (r w)) (s (r z)) (s one) (s two) size orbitTable table (s seed.condition.term) (s member.eta) →
      ∀ background : OrbitBackground Θ (s (r w)) (s (r z)) (s (r f)) (s width) (s i) (s seed.condition.scope) params,
      Derives Θ (.equal (s (show ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
        seed.left seed.right seed.condition.guard.localGuard from seed.parts).queries.guardFree.direct) background.base) →
      Derives Θ (StructuralListFieldSyntax.field (s (r w)) orbitTable (s (r z)) boundTerm) →
      Derives Θ (SyntaxTermSyntax.term (s (r w)) (s (r z)) (s seed.condition.scope) boundTerm) →
      Derives Θ (ForcingCollectionFamilyOpening.renamedThroughFamily (s (r w)) (s (r z)) (s parent) (s η.scope)
        (s seed.child.scope) (s seed.condition.scope) (s (η.images 2)) (s (η.images 3))
        (s (seed.child.images 2)) (s (seed.child.images 3)) (s (seed.condition.images 2)) (s (seed.condition.images 3)) (s I) boundTerm) →
      Derives Θ (out.rename s)) : Derives Δ out := by
  have inRange := SyntaxNumerals.less zf 1 2 (by decide) _ _ w1 arity
  refine IndexQuery.with_returned_openings cover zf η seed bg free hj out ?_
  intro d Θ s terms params zf₁ move raised finalBg changes read findOperand
  have hw := Derives.conjL (.conjL seed.condition.opened)
  have hz := Derives.conjL (.conjR (.conjL seed.condition.opened))
  have boundResult := findOperand (s (r z)) (s I) (move (SyntaxNumerals.range zf 0 _ _ hw hz))
    (move (SyntaxNumerals.less zf 0 2 (by decide) _ _ hz arity))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move boundHead))
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (moveRow h))
  let child := seed.child.map s move
  let condition := seed.condition.map s move
  let parts : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
      seed.left seed.right seed.condition.guard.localGuard := seed.parts
  let v : ForcingCollectionFamilyOpening.ReturnedSeed Θ row.leafEvidence e (e w) (e z) (e (row.gs 1))
      (s n₂) (s n₃) (s η.scope) (s col.direct) (s V) (s raw) (s Q) (s η.guard.localGuard) :=
    ⟨s seed.inner, s seed.both, child, condition, s seed.left, s seed.right, parts.map s move⟩
  have law : BackgroundInterval Θ (e w) (e (sc 1)) (s lawArity) (s lawTable) (s bg.base) := by
    intro n Ξ t j i x zz step
    exact atLaw (t ∘ s) j i x zz (fun h => of_eq (rename_comp _ s t) (step (move h)))
  have transported := move origin
  simp only [ForcingCollectionFamilyOpening.renamedThroughFamily, Formula.rename, SyntaxRenameTermSyntax.renamed_rename,
    ForcingCollectionFamilyOpening.renamedThroughSeed_rename, Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last] at transported
  have family := read (s one) (s Y) (s member.family) (move inRange)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move (.conjR familyFields))) transported
  refine OrbitCover.with_seed_membership (r := e) (row := row) (η.map s move) (col.map s move)
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ s) (move site)) v (member.map s move) raised zf₁ keep
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move free))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move w1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move w2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move arity))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n40))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move n33))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move etaAt)) family finalBg law
    (of_eq (successor_rename _ _ s) (move indexStep)) (move lawNat) (move indexNat) (move tableNat)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (move indexCell)) changes (move hc)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ s) (move chain)) (out.rename s) ?_
  intro n Ξ t etaTable table size code result zf₂ step quote sub proof first second slots sameGuard
  let u := t ∘ s
  have pass {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (step (move h))
  apply of_eq (rename_comp out s t).symm
  refine eliminate_objects zf₂ 1 (fun a x => (StructuralListFieldSyntax.field (a (u (r w))) (a (t terms)) (a (u (r z))) (x 0)).conj
    (ForcingCollectionFamilyOpening.renamedThroughFamily (a (u (r w))) (a (u (r z))) (a (u parent)) (a (u η.scope))
      (a (u seed.child.scope)) (a (u seed.condition.scope)) (a (u (η.images 2))) (a (u (η.images 3))) (a (u (seed.child.images 2)))
      (a (u (seed.child.images 3))) (a (u (seed.condition.images 2))) (a (u (seed.condition.images 3))) (a (u I)) (x 0)))
    (of_eq (returnedOperand_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t) (step boundResult)) (out.rename u) ?_
  intro d₂ Ω a x zf₃ enter value
  let e₃ := a ∘ u
  have carry {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F u a) (enter (pass h))
  have query := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ a) (enter sub)
  have actual := slots.map a enter
  have read := slots.bound a zf₃ enter (.conjL value)
  have inside := SyntaxNumerals.less zf₃ 2 4 (by decide) _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₃) (carry w2)) actual.arity
  have term := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))) inside read
  exact of_eq (rename_comp out u a).symm (use e₃ (a (t terms)) (a (t params)) (a etaTable) (a table) (a size) (a code) (a result) (x 0)
    zf₃ carry (of_eq (PureQuotationSyntax.formula_rename _ _ _ a) (enter quote)) query (of_eq (implication_rename _ _ _ _ _ _ a) (enter proof))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ a) (enter first)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ a) (enter second))
    actual (finalBg.map (a ∘ t) (fun h => of_eq (rename_comp _ t a) (enter (step h)))) (enter sameGuard) (.conjL value) term (.conjR value))

def QuotedWitness.map {bs fs : PureSyntaxQuotation.Ctx} {form : PureSyntaxQuotation.Fm (.set :: bs) fs} {m l} {Γ : Context m} {Δ : Context l} {w z j b a table args raw result G : Fin m}
    (I : QuotedWitness form Γ w z j b a table args raw result G) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    QuotedWitness form Δ (r w) (r z) (r j) (r b) (r a) (r table) (r args) (r raw) (r result) (r G) :=
  ⟨r I.matrix, r I.next, r I.one, r I.scope, r I.term, r ∘ I.images, r ∘ I.outputs,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move I.quote),
    of_eq (successor_rename _ _ r) (move I.nextAt),
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move I.opened),
    mapGuard I.guard r move⟩

abbrev OrbitName.map {m l} {Γ : Context m} {Δ : Context l} {w z j b a table args raw result G : Fin m}
    (I : OrbitName Γ w z j b a table args raw result G) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) := QuotedWitness.map I r move

/-- The actual bound witness legitimates its own canonical name query. -/
theorem OrbitName.canonical_domain_on {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G f K whole graph selected nil bare Q actual : Fin m}
    (I : OrbitName Γ w z j b a table args raw result G)
    (domain : IndexQuery Γ (orbitSide false) w z j I.scope I.next (I.outputs 7) (I.images 9) I.guard.localGuard)
    (fields : ∀ u : Fin 40, Derives Γ (ForcingAtomicMonoImages.route u.val u.val w actual (I.images 9)))
    (one : Derives Γ (successor a z))
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z I.scope actual K I.term whole graph selected))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil selected z j z I.scope bare Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z I.scope I.guard.localGuard Q) := by
  have base := Derives.conjL I.opened
  have wt := Derives.conjL base
  have zt := Derives.conjL (.conjR base)
  have fresh := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I.opened
  have head := StructuralListFieldCons.zero_value zf _ _ _ _ _ wt (SyntaxTerms.range zf _ _ _ _ wt fresh)
    read.tailNatural read.prefixed zt
  have width := SyntaxNumeralSyntax.intro_succ 1 _ _ (SyntaxNumeralSyntax.intro_succ 0 _ _ zt one) I.nextAt
  have same := ForcingAtomicMonoImages.bound_domain_matches_canonical zf ForcingTargetTheory.constructibleNameDomain
    (0 : Fin 2) (fun i => i.castSucc) (fun _ => rfl) wt zt width (.conjL (.conjR (.conjR (.conjL values))))
    zt head fields values
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w domain.raw) orbit_name_domain_at_zero) domain.quote)
    quote domain.query query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same domain.positive

theorem OrbitName.canonical_domain {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G f K whole graph selected nil bare Q : Fin m}
    (I : OrbitName Γ w z j b a table args raw result G)
    (props : OrbitProperties Γ w z j I.scope I.next (I.outputs 7) (I.images 9) (I.outputs 8) I.guard.localGuard)
    (bg : OrbitBackground Γ w z f j K I.scope (I.images 9))
    (one : Derives Γ (successor a z))
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z I.scope bg.base K I.term whole graph selected))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil selected z j z I.scope bare Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z I.scope I.guard.localGuard Q) :=
  I.canonical_domain_on zf ⟨props.nameRaw, props.name, props.nameQuote, .conjL (.conjR props.parts), props.qualifiedName⟩
    bg.fields one values quote query

private theorem OrbitName.with_properties {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G : Fin m} (I : OrbitName Γ w z j b a table args raw result G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      OrbitProperties Δ (r w) (r z) (r j) (r I.scope) (r I.next) (r (I.outputs 7)) (r (I.images 9))
        (r (I.outputs 8)) (r I.guard.localGuard) → Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I.opened
  have shape : orbitMatrix = .conj (orbitSide false) (orbitSide true) := rfl
  have q := of_eq (congrArg (fun form => PureQuotationSyntax.formula form w I.matrix) shape) I.quote
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false (orbitSide false) (orbitSide true)
    w (I.outputs 7) (I.images 9) I.next j z I.scope I.matrix (I.outputs 8) hw q read.query out ?_
  intro l Δ r a₁ a₂ A B zf₁ move nameQuote edgesQuote parts
  have hω := of_eq (omega_rename _ r) (move hw)
  have h0 := of_eq (empty_rename _ r) (move hz)
  have typedA := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR parts))
  have typedB := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR parts))
  have typedParent := of_eq (formulaCode_rename _ _ _ _ r) (move (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query))
  have guardType := of_eq (formulaCode_rename _ _ _ _ r) (move I.guard.typed)
  have positive := of_eq (implication_rename _ _ _ _ _ _ r) (move I.guard.propertyProof)
  have name := ForcingRelationGuardProof.project zf₁ test false (r w) (r z) (r I.scope) A B (r (I.outputs 8))
    hω h0 typedA typedB typedParent (.conjL parts)
  have covers := ForcingRelationGuardProof.project zf₁ test true (r w) (r z) (r I.scope) A B (r (I.outputs 8))
    hω h0 typedA typedB typedParent (.conjL parts)
  exact use r zf₁ move ⟨a₁, a₂, A, B, nameQuote, edgesQuote, parts,
    ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ hω h0 guardType typedParent typedA positive name,
    ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ hω h0 guardType typedParent typedB positive covers⟩

theorem with_quoted_witness {bs fs : PureSyntaxQuotation.Ctx} (form : PureSyntaxQuotation.Fm (.set :: bs) fs)
    {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G Bot : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (quote : Derives Γ (PureQuotationSyntax.formula (.existsE .set form) w raw))
    (actual : Derives Γ (substituted w table args a j z b raw result))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ I : QuotedWitness form Δ (r w) (r z) (r j) (r b) (r a) (r table) (r args) (r raw) (r result) (r G),
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) I.scope I.guard.localGuard (r Bot))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Bot
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree form)
    w hw out ?_
  intro l Δ r v zf₁ move quotes
  have hω := of_eq (omega_rename _ r) (move hw)
  have child : Derives Δ (PureQuotationSyntax.formula form (r w) (v 0)) := quotes 0
  have source := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote)
  have head : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r raw)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf₁ 10 [PureSyntaxQuotation.formulaTree form]
      (r w) (r raw) (fun _ => v 0) hω (.conjI child (.eqRefl _)) source
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move actual)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atQ)
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r a) hω (.conjL (.conjL lists)) (out.rename r) ?_
  intro k Ξ s next zf₂ lift succ_
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (lift (move h))
  have binder := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (lift head)
  have sub := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass actual)
  apply of_eq (rename_comp out r s).symm
  refine ForcingExistentialTransfer.with_paired_query_openings zf₂ false (e w) (e z) (e a) (e j) next (e b)
    (e table) (e args) (e raw) (e raw) (s (v 0)) (s (v 0)) (e result) (e result)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) succ_ binder binder sub sub
    (out.rename e) ?_
  intro n Θ t one scope term images outputs _ zf₃ up opened _
  let u := t ∘ e
  have keep {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P e t) (up (pass h))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ u).symm
  refine ForcingFilterAssignment.refute_opened zf₃ opened (u G) (u Bot)
    (of_eq (formulaCode_rename _ _ _ _ u) (keep typed)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ u) (keep bottom))
    (of_eq (implication_rename _ _ _ _ _ _ u) (keep positive)) ?_
  intro n₁ Λ d zf₄ step guard
  let ρ := d ∘ u
  let back := d ∘ t ∘ s
  have push {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P u d) (step (keep h))
  have carried {P : Formula l} (h : Derives Δ P) :=
    of_eq (rename_comp P s (d ∘ t)) (of_eq (rename_comp _ t d) (step (up (lift h))))
  let I : QuotedWitness form Λ (ρ w) (ρ z) (ρ j) (ρ b) (ρ a) (ρ table) (ρ args) (ρ raw) (ρ result) (ρ G) :=
    ⟨back (v 0), d (t next), d one, d scope, d term, d ∘ images, d ∘ outputs,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ back) (carried child),
    of_eq (successor_rename _ _ (d ∘ t)) (of_eq (rename_comp _ t d) (step (up succ_))),
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d) (step opened), guard⟩
  exact use ρ zf₄ push I

/-- Keep the actual five openings of the product-density conclusion. Each new
table extends the renamed table of the preceding witness. -/
structure EntryWitnesses {m} (Γ : Context m) (w z j b a T S raw result G : Fin m) where
  condition : QuotedWitness (exBody entryWitnesses) Γ w z j b a T S raw result G
  child : QuotedWitness (exBody (exBody entryWitnesses)) Γ w z j condition.scope condition.next (condition.outputs 7) (condition.images 9) condition.matrix (condition.outputs 8) condition.guard.localGuard
  label : QuotedWitness (exBody (exBody (exBody entryWitnesses))) Γ w z j child.scope child.next (child.outputs 7) (child.images 9) child.matrix (child.outputs 8) child.guard.localGuard
  edge : QuotedWitness (exBody (exBody (exBody (exBody entryWitnesses)))) Γ w z j label.scope label.next (label.outputs 7) (label.images 9) label.matrix (label.outputs 8) label.guard.localGuard
  index : QuotedWitness (entryFactsAtTerms) Γ w z j edge.scope edge.next (edge.outputs 7) (edge.images 9) edge.matrix (edge.outputs 8) edge.guard.localGuard

theorem QuotedWitness.refute_next {bs fs : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: bs) fs}
    {m} {Γ : Context m} {w z j b a T S raw result G Bot : Fin m}
    (v : QuotedWitness (.existsE .set body) Γ w z j b a T S raw result G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ u : QuotedWitness body Δ (r w) (r z) (r j) (r v.scope) (r v.next) (r (v.outputs 7))
        (r (v.images 9)) (r v.matrix) (r (v.outputs 8)) (r v.guard.localGuard),
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) u.scope u.guard.localGuard (r Bot))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z v.scope v.guard.localGuard Bot) := by
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  exact with_quoted_witness body zf hw hz v.guard.typed bottom v.quote read.query v.guard.propertyProof use

/-- The original product table, extended by its selected height and two ranks. -/
structure SeparationRankOpenings {m} (Γ : Context m) (w z j b a T S raw result G : Fin m) where
  height : QuotedWitness (exBody separationRanks) Γ w z j b a T S raw result G
  ambient : QuotedWitness (exBody (exBody separationRanks)) Γ w z j height.scope height.next
    (height.outputs 7) (height.images 9) height.matrix (height.outputs 8) height.guard.localGuard
  small : QuotedWitness (exBody (exBody (exBody separationRanks))) Γ w z j ambient.scope ambient.next
    (ambient.outputs 7) (ambient.images 9) ambient.matrix (ambient.outputs 8) ambient.guard.localGuard

abbrev RefuteAtSeparationRanks {m} (Γ : Context m) (w z j b a T S G : Fin m) :=
  ∀ {Bot : Fin m}, Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot) →
    (∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ ranks : SeparationRankOpenings Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) raw result (r G),
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z)
          ranks.small.scope ranks.small.guard.localGuard (r Bot))) →
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot)

/-- Discharge the three existentials of the rank query under its checked guard. -/
theorem IndexQuery.refute_at_separation_ranks {m} {Γ : Context m} {w z j b a T S G : Fin m}
    (q : IndexQuery Γ separationRanks w z j b a T S G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) : RefuteAtSeparationRanks Γ w z j b a T S G := by
  intro Bot bottom use
  refine with_quoted_witness (exBody separationRanks) zf hw hz typed bottom q.quote q.query q.positive ?_
  intro l Δ r zf₁ move height
  refine height.refute_next (body := exBody (exBody separationRanks)) zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom)) ?_
  intro k Θ s zf₂ lift ambient
  let e := s ∘ r
  have pass {F : Formula m} (proof : Derives Γ F) := of_eq (rename_comp F r s) (lift (move proof))
  refine ambient.refute_next (body := exBody (exBody (exBody separationRanks))) zf₂
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass bottom)) ?_
  intro n Ξ t zf₃ step small
  let u := t ∘ e
  have keep {F : Formula m} (proof : Derives Γ F) := of_eq (rename_comp F e t) (step (pass proof))
  exact use u (u q.raw) (u q.result) zf₃ keep ⟨(height.map s lift).map t step, ambient.map t step, small⟩

/-- Discharge the admitted density clause by opening its five source
existentials in order, retaining the scope and substitution of each one. -/
theorem OrbitClause.refute_entry_witnesses {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G q Bot : Fin m} (c : OrbitClause entryInputs entryWitnesses Γ w z j b a T S G q)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (roots : EntryInputProofs c)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : EntryWitnesses Δ (r w) (r z) (r j) (r b) (r c.next) (r c.table) (r S)
        (r c.rawB) (r c.consequent) (r G),
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) v.index.scope v.index.guard.localGuard (r Bot))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  refine with_quoted_witness (exBody entryWitnesses) zf hw hz typed bottom c.right
    (.conjR (.conjR c.parts)) (c.apply_at zf hw hz typed (c.admit_entry_inputs zf hw hz typed roots)) ?_
  intro l Δ r zf₁ move condition
  refine QuotedWitness.refute_next (body := exBody (exBody entryWitnesses)) condition zf₁ (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom)) ?_
  intro k Θ s zf₂ lift child
  let e := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) := of_eq (rename_comp F r s) (lift (move hF))
  refine QuotedWitness.refute_next (body := exBody (exBody (exBody entryWitnesses))) child zf₂ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass bottom)) ?_
  intro n Ξ t zf₃ step label
  let f := t ∘ e
  have keep {F : Formula m} (hF : Derives Γ F) := of_eq (rename_comp F e t) (step (pass hF))
  refine QuotedWitness.refute_next (body := exBody (exBody (exBody (exBody entryWitnesses)))) label zf₃ (of_eq (omega_rename _ f) (keep hw))
    (of_eq (empty_rename _ f) (keep hz)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ f) (keep bottom)) ?_
  intro d Λ u zf₄ up edge
  let g := u ∘ f
  have carry {F : Formula m} (hF : Derives Γ F) := of_eq (rename_comp F f u) (up (keep hF))
  refine QuotedWitness.refute_next (body := entryFactsAtTerms) edge zf₄ (of_eq (omega_rename _ g) (carry hw))
    (of_eq (empty_rename _ g) (carry hz)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ g) (carry bottom)) ?_
  intro o Ω v zf₅ last_ index
  let h := v ∘ g
  have send {F : Formula m} (hF : Derives Γ F) := of_eq (rename_comp F g v) (last_ (carry hF))
  exact use h zf₅ send
    ⟨((((condition.map s lift).map t step).map u up).map v last_), (((child.map t step).map u up).map v last_),
      (label.map u up).map v last_, edge.map v last_, index⟩

/-- Replay product density at the supplied x, p and q. After the caller
identifies the three positive inputs, the fresh entry is available with its
actual arity and substitutions for the continuation of the parent refutation. -/
theorem ProductDensity.refute_entry {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G x p q Bot : Fin m} (density : ProductDensity Γ w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot)) (arity : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (xt : Derives Γ (SyntaxTermSyntax.term w z b x)) (pt : Derives Γ (SyntaxTermSyntax.term w z b p))
    (qt : Derives Γ (SyntaxTermSyntax.term w z b q))
    (atQuery : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ tx tp : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r x) (r T) tx) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r p) tx tp) →
      ∀ c : OrbitClause entryInputs entryWitnesses Δ (r w) (r z) (r j) (r b) a₂ tp (r S) (r G) (r q),
        Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
        EntryInputProofs c ∧ (∀ {d} {Θ : Context d} (s : Fin l → Fin d), ZFContext.Evidence Θ →
          (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
          ∀ v : EntryWitnesses Θ (s (r w)) (s (r z)) (s (r j)) (s (r b)) (s c.next)
            (s c.table) (s (r S)) (s c.rawB) (s c.consequent) (s (r G)),
            Derives Θ (SyntaxNumeralSyntax.numeral 4 (s c.next)) →
            Derives Θ (implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z)) v.index.scope v.index.guard.localGuard (s (r Bot))))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Bot
  refine density.at_terms zf hw hz typed xt pt qt out ?_
  intro l Δ r a₁ a₂ tx tp zf₁ move first second xCell pCell c
  obtain ⟨roots, finish⟩ := atQuery r a₁ a₂ tx tp zf₁ move xCell pCell c first second
  have width := SyntaxNumeralSyntax.intro_succ 3 _ _ (SyntaxNumeralSyntax.intro_succ 2 _ _
    (SyntaxNumeralSyntax.intro_succ 1 _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move arity)) first) second) c.succ_
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine c.refute_entry_witnesses zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom)) roots ?_
  intro d Θ s zf₂ lift v
  exact finish s zf₂ lift v (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift width))

/-- Refute the original bound at the five witnesses of a single product entry. -/
abbrev AtProductEntry {m} (Γ : Context m) (w z j b a T args G x p q Bot : Fin m)
    (atIndex : ∀ {d}, Context d → (Fin m → Fin d) → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → Prop :=
      fun Θ _ w z _ scope _ _ _ guard _ bot => Derives Θ (implication (OriginalAxiomCodeTest.test false) w z scope guard bot)) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ tx tp : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r x) (r T) tx) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r p) tx tp) →
      ∀ c : OrbitClause entryInputs entryWitnesses Δ (r w) (r z) (r j) (r b) a₂ tp (r args) (r G) (r q),
        Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
        ∀ {d} {Θ : Context d} (s : Fin l → Fin d), ZFContext.Evidence Θ →
          (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
          ∀ v : EntryWitnesses Θ (s (r w)) (s (r z)) (s (r j)) (s (r b)) (s c.next)
            (s c.table) (s (r args)) (s c.rawB) (s c.consequent) (s (r G)),
            Derives Θ (SyntaxNumeralSyntax.numeral 4 (s c.next)) →
            atIndex Θ (s ∘ r) (s (r w)) (s (r z)) (s (r j)) v.index.scope v.index.next (v.index.outputs 7)
              (v.index.images 9) v.index.guard.localGuard (s a₂) (s (r Bot))

theorem with_typed_table_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w a z b T i : Fin m} (hw : Derives Γ (omega w)) (list : Derives Γ (termList w a z b T))
    (inside : Derives Γ (.mem i a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r T) (r i) x) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) x) → Derives Δ (out.rename r)) : Derives Γ out := by
  have iw := StructuralListTraceOrder.member_member zf _ _ _ hw (.conjL list) inside
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r T) (r i) (v 0))) (StructuralListFieldValues.exists_value zf _ _ _ hw iw) out ?_
  intro l Δ r v zf₁ move data
  exact use r (v 0) zf₁ move (.conjR data) (SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _
    (of_eq (termList_rename _ _ _ _ _ r) (move list)) (move inside) (.conjR data))

theorem carrier_at_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w free args K pos carrier : Fin m} (hw : Derives Γ (omega w)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos))
    (atFree : Derives Γ (StructuralListFieldSyntax.field w free pos carrier))
    (atK : Derives Γ (StructuralListFieldSyntax.field w free K carrier))
    (fields : ProductBackground Γ w free args) :
    Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args) ∧ Derives Γ (StructuralListFieldSyntax.field w args pos carrier) := by
  have read := ForcingAtomicMonoImages.use_route 33 33 w free args pos pos carrier (fields 33) h33 h33 atFree
  exact ⟨route_known_fields zf hw hK h33 atK read, read⟩

/-- Use membership forced at p together with the actual stronger condition q ∈ P, q ≤ p. -/
theorem PointMember.refute_at_product_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b a T args names free G Aq x p q Bot nil pos carrier Native
      headRaw head node guardQ : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (density : ProductDensity Γ w z j b a T args G)
    (typed : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (xt : Derives Γ (SyntaxTermSyntax.term w z b x)) (pTerm : Derives Γ (SyntaxTermSyntax.term w z b p))
    (qt : Derives Γ (SyntaxTermSyntax.term w z b q))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w names z x))
    (sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args))
    (carrierRoute : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (fields : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args))
    (atP : Derives Γ (StructuralListFieldSyntax.field w free j p))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w args pos carrier))
    (native : Derives Γ (ForcingMemberGuardOpening.result w q carrier Native))
    (member : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Native))
    (opened : Derives Γ (ForcingGuardOpening.result true ForcingTargetTheory.constructibleOrder
      w z f b q free headRaw head node guardQ))
    (below : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guardQ))
    (finish : AtProductEntry Γ w z j b a T args G x p q Bot) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  refine density.refute_entry zf point.omega point.zero typed bottom arity xt pTerm qt ?_
  intro l Δ r a₁ a₂ tx tp zf₁ move cx cp c s1 s2
  refine ⟨?_, finish r a₁ a₂ tx tp zf₁ move cx cp c s1 s2⟩
  have pt := point.map r move
  have h1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move arity)
  have h2 := SyntaxNumeralSyntax.intro_succ 1 _ _ h1 s1
  have h4 := SyntaxNumeralSyntax.intro_succ 3 _ _ (SyntaxNumeralSyntax.intro_succ 2 _ _ h2 s2) c.succ_
  have width := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)
  have table := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ point.omega density.query))
  have routes := pt.entry_tables_at_fields zf₁
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move carrierRoute))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (fields i))) c width
    h1 h2 h4
    (move (.conjL (.conjL (.conjR (.conjR table))))) (move (SyntaxTerms.range zf _ _ _ _ point.omega xt))
    (move (SyntaxTerms.range zf _ _ _ _ point.omega pTerm)) cx cp
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move xAt))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move sigmaAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atP))
  intro d Θ s
  exact pt.entry_inputs zf₁ c routes width h1 h4 (of_eq (termList_rename _ _ _ _ _ r) (move emptyTable))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h33))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atCarrier))
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ r) (move native))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move member))
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move opened))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move below)) s

theorem PointMember.refute_at_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j K b a T args names original free G Aq x p q Bot nil pos carrier Native
      headRaw head node guardQ : Fin m}
    (point : PointMember Γ w z f b names free G Aq)
    (density : ProductDensity Γ w z j b a T args G)
    (typed : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (xt : Derives Γ (SyntaxTermSyntax.term w z b x)) (pTerm : Derives Γ (SyntaxTermSyntax.term w z b p))
    (qt : Derives Γ (SyntaxTermSyntax.term w z b q))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w names z x))
    (sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 2 40 w names args))
    (aligned : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K original))
    (fields : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w original args))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b original j p free))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w args pos carrier))
    (native : Derives Γ (ForcingMemberGuardOpening.result w q carrier Native))
    (member : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Native))
    (opened : Derives Γ (ForcingGuardOpening.result true ForcingTargetTheory.constructibleOrder
      w z f b q free headRaw head node guardQ))
    (below : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guardQ))
    (finish : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a₁ a₂ tx tp : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r x) (r T) tx) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r p) tx tp) →
      ∀ c : OrbitClause entryInputs entryWitnesses Δ (r w) (r z) (r j) (r b) a₂ tp (r args) (r G) (r q),
        Derives Δ (successor a₁ (r a)) → Derives Δ (successor a₂ a₁) →
        ∀ {d} {Θ : Context d} (s : Fin l → Fin d), ZFContext.Evidence Θ →
          (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
          ∀ v : EntryWitnesses Θ (s (r w)) (s (r z)) (s (r j)) (s (r b)) (s c.next)
            (s c.table) (s (r args)) (s c.rawB) (s c.consequent) (s (r G)),
            Derives Θ (SyntaxNumeralSyntax.numeral 4 (s c.next)) →
            Derives Θ (implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z))
              v.index.scope v.index.guard.localGuard (s (r Bot)))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  have atP : Derives Γ (StructuralListFieldSyntax.field w free j p) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace
      (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj point.width))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have prefix_ (i : Fin 41) := route_before_condition zf i hj point.width replace
  apply point.refute_at_product_fields zf density typed bottom arity hj xt pTerm qt xAt sigmaAt
    (ForcingAtomicMonoImages.route_compose zf point.omega (prefix_ 40) (carrier_route zf point.omega hk aligned (fields 33)))
    (fun i => ForcingAtomicMonoImages.route_compose zf point.omega (prefix_ i.castSucc) (fields i)) atP emptyTable
    h33 atCarrier native member opened below
  intro l Δ r a₁ a₂ tx tp zf₁ move cx cp c s1 s2 d Θ s zf₂ lift v width
  exact finish r a₁ a₂ tx tp zf₁ move cx cp c s1 s2 s zf₂ lift v width

private theorem with_orbit_name {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G Bot : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (quote : Derives Γ (PureQuotationSyntax.formula (quotedMatrix ForcingCollectionFamilyBound.nameFamilyBody) w raw))
    (actual : Derives Γ (substituted w table args a j z b raw result))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ I : OrbitName Δ (r w) (r z) (r j) (r b) (r a) (r table) (r args) (r raw) (r result) (r G),
        OrbitProperties Δ (r w) (r z) (r j) I.scope I.next (I.outputs 7) (I.images 9) (I.outputs 8) I.guard.localGuard →
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) I.scope I.guard.localGuard (r Bot))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  have shape : quotedMatrix ForcingCollectionFamilyBound.nameFamilyBody = .existsE .set orbitMatrix := rfl
  refine with_quoted_witness orbitMatrix zf hw hz typed bottom (shape ▸ quote) actual positive ?_
  intro n₁ Λ ρ zf₄ push I
  let localOut := implication (OriginalAxiomCodeTest.test false) (ρ w) (ρ z) I.scope I.guard.localGuard (ρ Bot)
  refine OrbitName.with_properties zf₄ I (of_eq (omega_rename _ ρ) (push hw)) (of_eq (empty_rename _ ρ) (push hz)) localOut ?_
  intro n₂ Ξ₂ kMap zf₅ last_ properties
  let σ := kMap ∘ ρ
  have carry {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P ρ kMap) (last_ (push h))
  exact of_eq (implication_rename _ _ _ _ _ _ kMap).symm (use σ zf₅ carry (I.map kMap last_) properties)

/-- Read an operand through the bound-image table of the actual opening.
The new operand is obtained from that table, with its native rename proof
for each matching source operand. -/
private theorem QuotedWitness.with_tail_operand {bs fs : PureSyntaxQuotation.Ctx} {form : PureSyntaxQuotation.Fm (.set :: bs) fs}
    {m} {Γ : Context m} {w z j b a T S raw result G i next : Fin m}
    (v : QuotedWitness form Γ w z j b a T S raw result G) (zf : ZFContext.Evidence Γ)
    (iw : Derives Γ (.mem i w)) (inside : Derives Γ (.mem i a)) (succ_ : Derives Γ (successor next i))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (value : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r (v.outputs 7)) (r next) value) →
      (∀ {d} {Θ : Context d} (s : Fin l → Fin d), ZFContext.Evidence Θ →
        (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) → ∀ old,
        Derives Θ (StructuralListFieldSyntax.field (s (r w)) (s (r T)) (s (r i)) old) →
        Derives Θ (SyntaxRenameTermSyntax.renamed (s (r w)) (s (r (v.images 2))) (s (r (v.images 3)))
          (s (r z)) (s (r b)) (s (r z)) (s (r v.scope)) old (s value))) → Derives Δ (out.rename r)) : Derives Γ out := by
  have base := Derives.conjL v.opened
  have hw := Derives.conjL base
  refine eliminate_objects zf 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r (v.images 8)) (r i) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw iw) out ?_
  intro l Δ r x zf₁ move operand
  let op := v.map r move
  have data_ := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ op.opened
  have hω := of_eq (omega_rename _ r) (move hw)
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL op.opened)))))))
  refine use r (x 0) zf₁ move (StructuralListFieldCons.successor_backward zf₁ _ _ _ _ _ _ _ hω
    (SyntaxTerms.range zf₁ _ _ _ _ hω term) data_.tailNatural (move iw) (of_eq (successor_rename _ _ r) (move succ_))
    data_.prefixed (.conjR operand)) ?_
  intro d Θ s zf₂ lift old field
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  let final := v.map e pass
  have link := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ old (s (x 0)) final.images
    (.conjL (.conjR final.opened)) (pass inside) field
  exact .impE (.conjL link) (.conjI (pass inside) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift (.conjR operand))))

/-- Track the opened child through the following three existential binders.
Its current value is at slot 3 of the nine-term table used by the entry facts. -/
theorem EntryWitnesses.with_child {m} {Γ : Context m} {w z j b a T S raw result G one two three : Fin m}
    (v : EntryWitnesses Γ w z j b a T S raw result G) (zf : ZFContext.Evidence Γ)
    (before : Derives Γ (SyntaxNumeralSyntax.numeral 4 a)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (atLabel atEdge child : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v.label.images 2)) (r (v.label.images 3)) (r z)
        (r v.child.scope) (r z) (r v.label.scope) (r v.child.term) atLabel) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v.edge.images 2)) (r (v.edge.images 3)) (r z)
        (r v.label.scope) (r z) (r v.edge.scope) atLabel atEdge) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v.index.images 2)) (r (v.index.images 3)) (r z)
        (r v.edge.scope) (r z) (r v.index.scope) atEdge child) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r (v.index.outputs 7)) (r three) child) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have base := Derives.conjL v.child.opened
  have hw := Derives.conjL base
  have h0 : Derives Γ (SyntaxNumeralSyntax.numeral 0 z) := .conjL (.conjR base)
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have opened := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.child.opened
  have head := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw (SyntaxTerms.range zf _ _ _ _ hw term)
    opened.tailNatural opened.prefixed h0
  have n6 := SyntaxNumeralSyntax.intro_succ 5 _ _ (SyntaxNumeralSyntax.intro_succ 4 _ _ before v.condition.nextAt) v.child.nextAt
  have n7 := SyntaxNumeralSyntax.intro_succ 6 _ _ n6 v.label.nextAt
  have n8 := SyntaxNumeralSyntax.intro_succ 7 _ _ n7 v.edge.nextAt
  refine v.label.with_tail_operand zf (SyntaxNumerals.range zf 0 _ _ hw h0) (SyntaxNumerals.less zf 0 6 (by decide) _ _ h0 n6)
    (ForcingCompilerQuotation.numeral_successor zf 0 _ _ h0 h1) out ?_
  intro l Δ r atLabel zf₁ move labelField labelFrom
  let edge := v.edge.map r move
  refine edge.with_tail_operand zf₁ (move (SyntaxNumerals.range zf 1 _ _ hw h1)) (move (SyntaxNumerals.less zf 1 7 (by decide) _ _ h1 n7))
    (of_eq (successor_rename _ _ r) (move (ForcingCompilerQuotation.numeral_successor zf 1 _ _ h1 h2))) (out.rename r) ?_
  intro d Θ s atEdge zf₂ lift edgeField edgeFrom
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  let index := v.index.map e pass
  apply of_eq (rename_comp out r s).symm
  refine index.with_tail_operand zf₂ (pass (SyntaxNumerals.range zf 2 _ _ hw h2)) (pass (SyntaxNumerals.less zf 2 8 (by decide) _ _ h2 n8))
    (of_eq (successor_rename _ _ e) (pass (ForcingCompilerQuotation.numeral_successor zf 2 _ _ h2 h3))) (out.rename e) ?_
  intro k Ξ t child zf₃ step childField childFrom
  let f := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  have carry {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (step (lift h))
  exact of_eq (rename_comp out e t).symm (use f (t (s atLabel)) (t atEdge) child zf₃ keep
    (labelFrom (t ∘ s) zf₃ carry (f v.child.term) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ f) (keep head)))
    (edgeFrom t zf₃ step (t (s atLabel)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (t ∘ s)) (carry labelField)))
    (childFrom id zf₃ (fun h => of_eq (Reverse.source_rename_id _).symm h) (t atEdge)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (step edgeField))) childField)

/-- Read the index, strengthened condition and child at 0, 1 and 5 in
the eleven-entry assignment. Their predecessors are read through the
actual fresh renaming at the index binder. -/
theorem QuotedWitness.with_seed_fields {m} {Γ : Context m} {w z j b a T S raw result G one four five : Fin m}
    (v : QuotedWitness indexWitness Γ w z j b a T S raw result G) (zf : ZFContext.Evidence Γ)
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 10 a))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h5 : Derives Γ (SyntaxNumeralSyntax.numeral 5 five)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (condition child : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FixedIndexFields Δ (r w) (r z) (r (v.outputs 7)) (r one) (r five) (r v.term) condition child →
      (∀ old, Derives Δ (StructuralListFieldSyntax.field (r w) (r T) (r z) old) →
        Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v.images 2)) (r (v.images 3)) (r z) (r b) (r z) (r v.scope) old condition)) →
      (∀ old, Derives Δ (StructuralListFieldSyntax.field (r w) (r T) (r four) old) →
        Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v.images 2)) (r (v.images 3)) (r z) (r b) (r z) (r v.scope) old child)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have base := Derives.conjL v.opened
  have hw := Derives.conjL base
  have hz : Derives Γ (SyntaxNumeralSyntax.numeral 0 z) := .conjL (.conjR base)
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have data_ := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  have fixed := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw (SyntaxTerms.range zf _ _ _ _ hw term)
    data_.tailNatural data_.prefixed hz
  -- Obtain the condition last, so its rename always refers to the actual
  -- head of the table preceding the fixed-index binder.
  refine v.with_tail_operand zf (SyntaxNumerals.range zf 4 _ _ hw h4) (SyntaxNumerals.less zf 4 10 (by decide) _ _ h4 arity)
    (ForcingCompilerQuotation.numeral_successor zf 4 _ _ h4 h5) out ?_
  intro l Δ r child zf₁ move childField childOrigin
  let op := v.map r move
  have hω := of_eq (omega_rename _ r) (move hw)
  have z0 := of_eq (SyntaxNumeralSyntax.numeral_rename 0 _ r) (move hz)
  refine op.with_tail_operand zf₁ (SyntaxNumerals.range zf₁ 0 _ _ hω z0)
    (SyntaxNumerals.less zf₁ 0 10 (by decide) _ _ z0 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move arity)))
    (ForcingCompilerQuotation.numeral_successor zf₁ 0 _ _ z0 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1))) (out.rename r) ?_
  intro d Θ s condition zf₂ lift conditionField conditionOrigin
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  exact of_eq (rename_comp out r s).symm (use e condition (s child) zf₂ pass
    ⟨of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1), of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h5),
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass fixed), conditionField,
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift childField)⟩
    (conditionOrigin id zf₂ (fun h => of_eq (Reverse.source_rename_id _).symm h)) (childOrigin s zf₂ lift))

/-- Open the fixed index returned for s≤r, and hand all three proofs to the
    caller under the fresh index guard before discharging it in the original scope. -/
theorem refute_at_fixed_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a table args raw result G Bot : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (quote : Derives Γ (PureQuotationSyntax.formula (andSide (impSide (allBody entryAtStronger) true) true) w raw))
    (actual : Derives Γ (substituted w table args a j z b raw result))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : QuotedWitness indexWitness Δ (r w) (r z) (r j) (r b) (r a) (r table) (r args) (r raw) (r result) (r G),
        IndexQuery Δ indexMember (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ indexLaw (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ initialIndexLaw (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ indexGeometry (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) v.scope v.guard.localGuard (r Bot))) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  have shape : andSide (impSide (allBody entryAtStronger) true) true = .existsE .set indexWitness := rfl
  refine with_quoted_witness indexWitness zf hw hz typed bottom (shape ▸ quote) actual positive ?_
  intro l Δ r zf₁ move v
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  let row : IndexQuery Δ indexWitness (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard :=
    ⟨v.matrix, v.outputs 8, v.quote, read.query, v.guard.propertyProof⟩
  refine with_index_facts zf₁ row (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    v.guard.typed _ ?_
  intro d Θ s zf₂ lift membership law initial geometry
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm (use (s ∘ r) zf₂
    (fun h => of_eq (rename_comp _ r s) (lift (move h))) (v.map s lift) membership law initial geometry)


def strongerGuard := impSide (allBody entryAtStronger) false
def strongerOutput := impSide (allBody entryAtStronger) true
def entryEquality := andSide strongerOutput false

abbrev StrongerEntryQuery {m} (Γ : Context m) (w z j b a T S G : Fin m) :=
  IndexQuery Γ entryAtStronger w z j b a T S G

/-- The shared parameters, carrier and old condition in the nine-slot entry. -/
structure EntryAssignment {m} (Γ : Context m) (w selected table args : Fin m) : Prop where
  background : ProductBackground Γ w selected args
  carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w selected args)
  condition : Derives Γ (ForcingAtomicMonoImages.route 41 4 w selected table)

theorem EntryAssignment.map {m l} {Γ : Context m} {Δ : Context l} {w selected table args : Fin m}
    (prior : EntryAssignment Γ w selected table args) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    EntryAssignment Δ (r w) (r selected) (r table) (r args) :=
  ⟨prior.background.map r move, of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move prior.carrier),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move prior.condition)⟩

theorem EntryAssignment.raised {m} {Γ : Context m} {w z b B a f n j T selected table args : Fin m}
    {left right : Fin 10 → Fin m} (prior : EntryAssignment Γ w selected table args) (zf : ZFContext.Evidence Γ)
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T selected left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B table args right))
    (bm : right 2 = left 2) (fm : right 3 = left 3) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hn : Derives Γ (SyntaxNumeralSyntax.numeral 9 n)) :
    EntryAssignment Γ w (left 9) (right 8) (right 9) := by
  have forward (i : Fin 42) (v : Fin 41) (h : Derives Γ (ForcingAtomicMonoImages.route i.val v.val w selected args)) :=
    background_after_opening_at_maps zf ground orbit (bm ▸ .eqRefl _) (fm ▸ .eqRefl _) hf hj i v h
  refine ⟨fun i => forward i.castSucc.castSucc i.castSucc (prior.background i), forward 40 33 prior.carrier, ?_⟩
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i k y zf₁ move hi hk read
  have wt := of_eq (omega_rename _ r) (move (.conjL (.conjL orbit)))
  let out := StructuralListFieldSyntax.field (r w) (r (right 8)) k y
  refine eliminate_objects zf₁ 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r selected)) (s i) (x 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ wt (SyntaxNumerals.range zf₁ 41 _ _ wt hi)) out ?_
  intro d Θ s x zf₂ lift original
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have ni := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift hi)
  have nk := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift hk)
  have old := ForcingAtomicMonoImages.use_route 41 4 _ _ _ _ _ _ (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass prior.condition)) ni nk (.conjR original)
  have iRange := SyntaxNumerals.less zf₂ 41 42 (by decide) _ _ ni (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
  have kRange := SyntaxNumerals.less zf₂ 4 9 (by decide) _ _ nk (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hn))
  have fromFree := ForcingWeakenedImages.free_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (s y) (e ∘ left)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ left e) (pass ground)) iRange (.conjR original)
  have toBound := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (s y) (e ∘ right)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ right e) (pass orbit)) kRange old
  have renamed := Derives.impE (.conjL fromFree) (.conjI iRange (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift read)))
  change Derives Θ (SyntaxRenameTermSyntax.renamed _ (e (left 2)) (e (left 3)) _ _ _ _ _ _) at renamed
  rw [← bm, ← fm] at renamed
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s).symm (.conjR (.impE (.conjR toBound) renamed))

/-- Matching bound and free maps carry the same old operand into both bound tables. -/
theorem bound_route_after_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a f n j b B T S U V i k : Fin m} {src dst : Nat} {left right : Fin 10 → Fin m}
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T S left))
    (orbit : Derives Γ (ForcingWeakenedImages.data w n j z b B U V right))
    (bm : right 2 = left 2) (fm : right 3 = left 3)
    (ni : Derives Γ (SyntaxNumeralSyntax.numeral src i)) (nk : Derives Γ (SyntaxNumeralSyntax.numeral dst k))
    (inI : Derives Γ (.mem i a)) (inK : Derives Γ (.mem k n))
    (source : Derives Γ (ForcingAtomicMonoImages.route src dst w T U)) :
    Derives Γ (ForcingAtomicMonoImages.route src dst w (left 8) (right 8)) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r h p y zf₁ move nh np read
  have wt := of_eq (omega_rename _ r) (move (.conjL (.conjL ground)))
  let out := StructuralListFieldSyntax.field (r w) (r (right 8)) p y
  refine eliminate_objects zf₁ 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r T)) (s h) (x 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ wt (SyntaxNumerals.range zf₁ _ _ _ wt nh)) out ?_
  intro d Θ s x zf₂ lift old
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have hi := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift nh)
  have hk := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift np)
  have ir := mem_subst (SyntaxNumerals.unique zf₂ src _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ni)) hi) (pass inI)
  have kr := mem_subst (SyntaxNumerals.unique zf₂ dst _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass nk)) hk) (pass inK)
  have before := ForcingAtomicMonoImages.use_route _ _ _ _ _ _ _ (x 0) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass source)) hi hk (.conjR old)
  have ml := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (s y) (e ∘ left)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ left e) (pass ground)) ir (.conjR old)
  have mr := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ (s y) (e ∘ right)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ right e) (pass orbit)) kr before
  have ren := Derives.impE (.conjL ml) (.conjI ir (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift read)))
  change Derives Θ (SyntaxRenameTermSyntax.renamed _ (e (left 2)) (e (left 3)) _ _ _ _ _ _) at ren
  rw [← bm, ← fm] at ren
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s).symm (.conjR (.impE (.conjR mr) ren))

structure StrongerEntryTables {m} (Γ : Context m) (w z j a b B C T S : Fin m) (rv nv : Fin 10 → Fin m) where
  first : Fin 10 → Fin m
  second : Fin 10 → Fin m
  conditionBound : first 2 = rv 2
  conditionFree : first 3 = rv 3
  nameBound : second 2 = nv 2
  nameFree : second 3 = nv 3
  atCondition : Derives Γ (ForcingWeakenedImages.data w a j z b B T S first)
  atName : Derives Γ (ForcingWeakenedImages.data w a j z B C (first 8) (first 9) second)

/-- Lift the nine-slot law first through the condition opening and then
    through its name opening. Instantiate the resulting law at the actual
    term in the final scope. -/
theorem with_entry_stronger_at_raised_term {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G B C W₁ W₂ G₁ G₂ s a₁ f₁ T₁ S₁ a₂ f₂ T₂ S₂ : Fin m}
    {rv nv : Fin 10 → Fin m}
    (law : IndexQuery Γ entryAtStronger w z j b a T S G)
    (hz : Derives Γ (empty z))
    (conditionMaps : Derives Γ (ForcingWeakenedImages.data w a₁ f₁ z b B T₁ S₁ rv))
    (nameMaps : Derives Γ (ForcingWeakenedImages.data w a₂ f₂ z B C T₂ S₂ nv))
    (weak₁ : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W₁))
    (weak₂ : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z B C G₁ W₂))
    (type₁ : Derives Γ (formulaCode w G₁ z B)) (type₂ : Derives Γ (formulaCode w G₂ z C))
    (support₁ : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B G₁ W₁))
    (support₂ : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z C G₂ W₂))
    (term : Derives Γ (SyntaxTermSyntax.term w z C s)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ path : StrongerEntryTables Δ (r w) (r z) (r j) (r a) (r b) (r B) (r C) (r T) (r S) (r ∘ rv) (r ∘ nv),
      OrbitClause strongerGuard strongerOutput Δ (r w) (r z) (r j) (r C) (r a) (path.second 8) (path.second 9) (r G₂) (r s) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let check := OriginalAxiomCodeTest.test false
  have hw := Derives.conjL (.conjL conditionMaps)
  have shape : entryAtStronger = .forallE .set (.imp strongerGuard strongerOutput) := rfl
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf law.query law.positive
    conditionMaps weak₁ hz out ?_
  intro l Δ r first value zf₁ move fb ff firstData firstQuery firstProof
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hz₁ := of_eq (empty_rename _ r) (move hz)
  have w₁ := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak₁)
  have root₁ := ForcingRelationGuardProof.chain zf₁ check (r w) (r z) (r B) (r G₁) (r W₁) value
    hw₁ hz₁ (of_eq (formulaCode_rename _ _ _ _ r) (move type₁))
    (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ w₁)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ firstQuery)
    (of_eq (implication_rename _ _ _ _ _ _ r) (move support₁)) firstProof
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf₁ firstQuery root₁
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move nameMaps))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak₂)) hz₁ (out.rename r) ?_
  intro n Ξ t second result zf₂ lift sb sf secondData query proved
  let e := t ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r t) (lift (move h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have hz₂ := of_eq (empty_rename _ e) (pass hz)
  have typ := of_eq (formulaCode_rename _ _ _ _ e) (pass type₂)
  have w₂ := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (pass weak₂)
  have root₂ := ForcingRelationGuardProof.chain zf₂ check (e w) (e z) (e C) (e G₂) (e W₂) result
    hw₂ hz₂ typ (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ w₂)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query)
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass support₂)) proved
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass law.quote)
  apply of_eq (rename_comp out r t).symm
  refine with_orbit_clause strongerGuard strongerOutput zf₂ hw₂ hz₂ typ
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass term))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (e law.raw)) shape) quoted)
    query root₂ (out.rename e) ?_
  intro k Θ u zf₃ step clause
  have keep {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P e u) (step (pass h))
  exact of_eq (rename_comp out e u).symm
    (use (u ∘ e) zf₃ keep ⟨(u ∘ t) ∘ first, u ∘ second, congrArg (u ∘ t) fb, congrArg (u ∘ t) ff,
      congrArg u sb, congrArg u sf,
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ first (u ∘ t))
        (of_eq (rename_comp _ t u) (step (lift firstData))),
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ second u) (step secondData)⟩ clause)

/-- Each of the five existential openings increases the original
four-term product assignment by one. -/
theorem EntryWitnesses.arity {m} {Γ : Context m} {w z j b a T S raw result G : Fin m}
    (v : EntryWitnesses Γ w z j b a T S raw result G) (before : Derives Γ (SyntaxNumeralSyntax.numeral 4 a)) :
    Derives Γ (SyntaxNumeralSyntax.numeral 9 v.index.next) := by
  have n5 := SyntaxNumeralSyntax.intro_succ 4 _ _ before v.condition.nextAt
  have n6 := SyntaxNumeralSyntax.intro_succ 5 _ _ n5 v.child.nextAt
  have n7 := SyntaxNumeralSyntax.intro_succ 6 _ _ n6 v.label.nextAt
  have n8 := SyntaxNumeralSyntax.intro_succ 7 _ _ n7 v.edge.nextAt
  exact SyntaxNumeralSyntax.intro_succ 8 _ _ n8 v.index.nextAt

private def entryFacts := andSide entryFactsAtTerms false
private def entryTail := andSide entryFactsAtTerms true
private def entryChildDomain := andSide entryTail false
private def entryChildCases := andSide entryTail true
private def entryChildMember := andSide entryChildCases false

private def entryOrderBody (R : Formula 42) : Formula 50 :=
  ReplacementPredicates.rel R (fun i : Fin 40 => old 9 i.castSucc)
    (old 4 (Fin.last 45)) (old 5 (Fin.last 44))

def entryOrderQuote (R : Formula 42) :
    PureSyntaxQuotation.Fm (fo_bound_context 9) (fo_bound_context 41) :=
  Syntax.formula (entryVariables 41 9) (entryOrderBody R)

private def entryOrderProjection (R : Formula 42) (H : Formula 41) :=
  let body := ForcingCollectionEntry.denseIndexFor R H
  let witnesses := impSide (allBody (allBody (allBody (quotedMatrix body)))) true
  let outputs := exBody (exBody (exBody (exBody (exBody witnesses))))
  andSide (andSide (andSide outputs false) true) false

private def fixedIndexAtom : Formula 52 := .mem (Fin.last 51) (old 10 (Fin.last 41))

private theorem fixed_index_member_shape (R : Formula 42) (H : Formula 41) (initial : Formula 52) :
    andSide (andSide (fixedIndexWitness (ForcingCollectionEntry.denseWithInitial R H initial)) true) false =
      Syntax.formula (entryVariables 41 11) fixedIndexAtom := by
  simp only [fixedIndexWitness, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote]
  apply congrArg (fun F => Syntax.formula (entryVariables 41 11) F)
  simp only [ForcingCollectionEntry.denseWithInitial, ForcingCollectionEntry.outputs, ForcingCollectionEntry.strongerIndex,
    sourceAll, sourceExists, sourceRight, sourceSide, ↓reduceIte]
  rfl

private theorem fixed_index_atom_tree :
    PureSyntaxQuotation.formulaTree (Syntax.formula (entryVariables 41 11) fixedIndexAtom) =
      ForcingCollectionPoint.memberTree true 10 := by
  simp only [fixedIndexAtom, Syntax.formula, old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename, YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound]
  rfl

theorem fixed_index_member_tree :
    PureSyntaxQuotation.formulaTree indexMember = ForcingCollectionPoint.memberTree true 10 :=
  (congrArg PureSyntaxQuotation.formulaTree (fixed_index_member_shape ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain))).trans
    fixed_index_atom_tree

private theorem entry_order_projection (R : Formula 42) (H : Formula 41) :
    entryOrderProjection R H = entryOrderQuote R := by
  simp only [entryOrderProjection, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote, entryOrderQuote]
  apply congrArg (fun F => Syntax.formula (entryVariables 41 9) F)
  rfl

/-- Select the positive r ≤ qE query in the actual nine-slot entry facts. -/
theorem with_entry_order {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G : Fin m}
    (facts : IndexQuery Γ entryFacts w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ (entryOrderQuote ForcingTargetTheory.constructibleOrder)
        (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let left := andSide entryFacts false
  let rest := andSide entryFacts true
  let whole : IndexQuery Γ (.conj left rest) w z j b a T S G := facts
  refine whole.split zf hw hz typed out ?_
  intro l Δ r zf₁ move _ right
  let more : IndexQuery Δ (.conj (andSide rest false) (andSide rest true))
      (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) := right
  refine more.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (out.rename r) ?_
  intro n Θ s zf₂ step order _
  have shape : andSide rest false = entryOrderQuote ForcingTargetTheory.constructibleOrder :=
    entry_order_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
  refine of_eq (rename_comp out r s).symm
    (use (s ∘ r) zf₂ (fun h => of_eq (rename_comp _ r s) (step (move h))) ?_)
  exact ⟨order.raw, order.result,
    of_eq (congrArg (fun F => PureQuotationSyntax.formula F (s (r w)) order.raw) shape) order.quote,
    order.query, order.positive⟩

private def entrySelectedReverseBound : Fin 1 → Fin 50 := fun _ => 5

private def entrySelectedReverseFree : Fin 42 → Fin 50 :=
  Fin.lastCases 4 (Fin.lastCases 42 (fun i : Fin 40 => i.castSucc.addNat 9))

private theorem entry_reverse_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote entrySelectedReverseBound entrySelectedReverseFree
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
      ForcingAtomicMonoImages.prefixQuote (entryOrderQuote R) := by
  have reversed : ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder R) =
      ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc)
        (Fin.last 41).castSucc (Fin.last 42) :=
    ForcingExistGuardsCode.reverse_relation R _ _ _
  rw [ForcingGuardCode.template_source, reversed, entryOrderQuote, entryOrderBody]
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_castSucc, Fin.lastCases_last, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
    entrySelectedReverseBound, entrySelectedReverseFree]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

/-- Transport the actual entry order to the reverse-order query opened on qE
    with r selected in its free column. -/
theorem compare_entry_order_from_direct {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b one nine f j nil D F T U raw Order G : Fin m}
    (entry : IndexQuery Γ (entryOrderQuote ForcingTargetTheory.constructibleOrder) w z j b nine T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h9 : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (atQ : Derives Γ (ForcingAtomicMonoImages.route 0 5 w D T))
    (atR : Derives Γ (ForcingAtomicMonoImages.route 41 4 w F T))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) w raw))
    (atOrder : Derives Γ (substituted w D F one f z b raw Order)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Order) := by
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf entrySelectedReverseBound entrySelectedReverseFree _ _
    (entry_reverse_quote ForcingTargetTheory.constructibleOrder) hw hz emptyTable h1 h42 h9 h41
    (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have compose {i k n : Nat} {A B : Fin m}
          (p : Derives Γ (ForcingAtomicMonoImages.route i k w A B))
          (q : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r B) flat)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)) q
      constructor
      · intro i
        refine Fin.cases ?_ (fun u => Fin.elim0 u) i
        exact compose atQ (front 5)
      · intro i
        refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
        · exact compose atR (front 4)
        · exact compose carrier (tail 33)
        · simpa only [entrySelectedReverseFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
            compose (background h) (tail h.castSucc))
    source entry.quote atOrder entry.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same entry.positive

/-- The carrier leaf of the actual nine-term entry assignment. -/
def entryMemberAtR : PureSyntaxQuotation.Fm (fo_bound_context 9) (fo_bound_context 41) :=
  .rel .membership (.cons (.bvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (4 : Fin 9)))
    (.cons (.fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (33 : Fin 41))) .nil))

private theorem entry_nine_term_selected_condition_membership_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    let witness := impSide (allBody (allBody (allBody (quotedMatrix
      (ForcingCollectionEntry.denseWithInitial R H seed))))) true
    let facts := exBody (exBody (exBody (exBody (exBody witness))))
    andSide (andSide facts false) false = entryMemberAtR := by
  dsimp only
  simp only [quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote]
  let member : Formula 50 := Formula.mem (Fin.last 45).castSucc.castSucc.castSucc.castSucc (old 9 (33 : Fin 41))
  calc
    _ = Syntax.formula (entryVariables 41 9) member := by
      apply congrArg (fun F => Syntax.formula (entryVariables 41 9) F)
      rfl
    _ = entryMemberAtR := by
      change Syntax.formula (entryVariables 41 9)
        (Formula.mem (Fin.last 45).castSucc.castSucc.castSucc.castSucc (old 9 (33 : Fin 41))) = _
      simp only [Syntax.formula, entryVariables_old, entryMemberAtR]
      simp only [entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
        YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
        YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound]
      rfl

theorem with_entry_member_at_r {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G : Fin m} (facts : IndexQuery Γ entryFacts w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ entryMemberAtR (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let whole : IndexQuery Γ (.conj (andSide entryFacts false) (andSide entryFacts true)) w z j b a T S G := facts
  refine whole.split zf hw hz typed out ?_
  intro l Δ r zf₁ move member _
  have shape : andSide entryFacts false = entryMemberAtR :=
    entry_nine_term_selected_condition_membership_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)
  exact use r zf₁ move ⟨member.raw, member.result,
    of_eq (congrArg (fun F => PureQuotationSyntax.formula F (r w) member.raw) shape) member.quote,
    member.query, member.positive⟩

private def entryCarrierBound : Fin 1 → Fin 50 := fun _ => 4

private def entryCarrierFree : Fin 42 → Fin 50 :=
  Fin.lastCases 4 (Fin.lastCases 42 (fun i : Fin 40 => i.castSucc.addNat 9))

private theorem entry_member_routed (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote entryCarrierBound entryCarrierFree (ForcingGuardCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote entryMemberAtR := by
  rw [ForcingGuardCode.template_source]
  rfl

/-- Compare the actual entry member with a direct native member query at r. -/
theorem entry_member_at_r_from_direct {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nine T U G one f nil D F raw Native : Fin m}
    (entry : IndexQuery Γ entryMemberAtR w z j b nine T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h9 : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (atR : Derives Γ (ForcingAtomicMonoImages.route 0 4 w D T))
    (selected : Derives Γ (ForcingAtomicMonoImages.route 41 4 w F T))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template false ForcingTargetTheory.constructibleOrder) w raw))
    (atNative : Derives Γ (substituted w D F one f z b raw Native)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Native) := by
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf entryCarrierBound entryCarrierFree _ _
    (entry_member_routed ForcingTargetTheory.constructibleOrder) hw hz emptyTable h1 h42 h9 h41
    (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have compose {i k n : Nat} {A B : Fin m}
          (p : Derives Γ (ForcingAtomicMonoImages.route i k w A B))
          (q : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r B) flat)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)) q
      constructor
      · intro i
        refine Fin.cases ?_ (fun v => Fin.elim0 v) i
        exact compose atR (front 4)
      · intro i
        refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
        · exact compose selected (front 4)
        · exact compose carrier (tail 33)
        · simpa only [entryCarrierFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
            compose (background h) (tail h.castSucc))
    source entry.quote atNative entry.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same entry.positive

private theorem entry_child_domain_slot (H : Formula 41) :
    Syntax.formula (entryVariables 41 9)
      (MinimalPredicates.pred H (fun i => old 9 i.castSucc) (Fin.last 46).castSucc.castSucc.castSucc) =
    ForcingAtomicMonoImages.boundDomainQuote H (3 : Fin 9) (fun i => i.castSucc) := by
  unfold MinimalPredicates.pred
  rw [Syntax.rename, ForcingAtomicMonoImages.boundDomainQuote]
  apply congrArg (fun roles => Syntax.formula roles H)
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.lastCases_last]
    all_goals rfl
  · simp only [Fin.lastCases_castSucc, entryVariables_old]

private theorem entry_child_domain_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    let witness := impSide (allBody (allBody (allBody (quotedMatrix
      (ForcingCollectionEntry.denseWithInitial R H seed))))) true
    let facts := exBody (exBody (exBody (exBody (exBody witness))))
    andSide (andSide facts true) false =
      Syntax.formula (entryVariables 41 9)
        (MinimalPredicates.pred H (fun i => old 9 i.castSucc) (Fin.last 46).castSucc.castSucc.castSucc) := rfl

private theorem entry_child_domain_at_three :
    entryChildDomain = ForcingAtomicMonoImages.boundDomainQuote ForcingTargetTheory.constructibleNameDomain
      (3 : Fin 9) (fun i => i.castSucc) :=
  (entry_child_domain_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
    (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)).trans
      (entry_child_domain_slot ForcingTargetTheory.constructibleNameDomain)

/-- Use the actual child field and shared background routes to prove its
    canonical domain query under the guard of the nine-slot entry. -/
theorem entry_child_canonical_domain {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b a T S G three child Base K Whole Graph Args Nil Bare DomQ : Fin m}
    (domain : IndexQuery Γ entryChildDomain w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 9 a))
    (position : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w T three child))
    (fields : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w Base S))
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z b Base K child Whole Graph Args))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w Bare))
    (query : Derives Γ (substituted w Nil Args z j z b Bare DomQ)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G DomQ) := by
  have same := ForcingAtomicMonoImages.bound_domain_matches_canonical zf ForcingTargetTheory.constructibleNameDomain
    (3 : Fin 9) (fun i => i.castSucc) (fun _ => rfl) hw hz width (.conjL (.conjR (.conjR (.conjL values))))
    position atChild fields values
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w domain.raw) entry_child_domain_at_three) domain.quote)
    quote domain.query query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same domain.positive

/-- Read the actual child's domain and forced membership under the guard of
the fifth opening. Instantiate the remaining strengthening law on the supplied
term in that scope; all three projections retain the same assignment. -/
private def entryChildMemberBound : Fin 2 → Fin 50 := Fin.cases 49 (fun _ => 3)

private def entryChildMemberFree : Fin 42 → Fin 50 :=
  Fin.lastCases 4 (Fin.lastCases 42 (fun i : Fin 40 => i.castSucc.addNat 9))

private def entryChildMemberSource : Fin 44 → Fin 50 :=
  Fin.lastCases (old 9 (Fin.last 40)) (Fin.lastCases (Fin.last 46).castSucc.castSucc.castSucc
    (Fin.lastCases (Fin.last 45).castSucc.castSucc.castSucc.castSucc
      (Fin.lastCases (old 9 (33 : Fin 41)) (fun i => old 9 i.castSucc))))

private def entryChildMemberBody (R : Formula 42) : Formula 50 :=
  ForcingAtomicRelations.forces false R (fun i => old 9 i.castSucc) (old 9 (33 : Fin 41))
    (Fin.last 46).castSucc.castSucc.castSucc (old 9 (Fin.last 40))
    (Fin.last 45).castSucc.castSucc.castSucc.castSucc

private theorem entry_child_member_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate false R).rename entryChildMemberSource = entryChildMemberBody R := by
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename, entryChildMemberBody,
    entryChildMemberSource, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

private theorem entry_child_member_quotation (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote entryChildMemberBound entryChildMemberFree (ForcingAtomicCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote (Syntax.formula (entryVariables 41 9) (entryChildMemberBody R)) := by
  rw [← entry_child_member_slots, Syntax.rename, ForcingAtomicCode.template_as_source,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingAtomicCode.sourceTemplate false R))
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => Fin.lastCases ?_ (fun v => ?_) h) k) j) i
  all_goals simp only [entryChildMemberSource, entryChildMemberFree, ForcingAtomicCode.sourceRoles,
    Fin.lastCases_castSucc, Fin.lastCases_last, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

private def entryChildMemberOf (R : Formula 42) (H : Formula 41) (seed : Formula 52) :=
  let witnesses := impSide (allBody (allBody (allBody (quotedMatrix (ForcingCollectionEntry.denseWithInitial R H seed))))) true
  let facts := exBody (exBody (exBody (exBody (exBody witnesses))))
  andSide (andSide (andSide facts true) true) false

private theorem entry_child_member_projection (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    entryChildMemberOf R H seed = Syntax.formula (entryVariables 41 9) (entryChildMemberBody R) := rfl

private theorem entry_child_member_template (R : Formula 42) (H : Formula 41) (seed : Formula 52) :
    ForcingAtomicMonoImages.routedQuote entryChildMemberBound entryChildMemberFree (ForcingAtomicCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote (n := 9) (k := 41) (entryChildMemberOf R H seed) :=
  (entry_child_member_quotation R).trans (congrArg ForcingAtomicMonoImages.prefixQuote
    (entry_child_member_projection R H seed).symm)

/-- Compare the actual native member query at r and the child member query
    on [index,edge,c,child,r,q,p,x,X]. The two native argument fields are
    read from the r-run using its [child,σ,params] name table. -/
theorem compare_entry_child_member_queries {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b two nine f j nil pair free table args raw code nativeQuery childQuery : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h9 : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (sigma : Derives Γ (ForcingAtomicMonoImages.route 0 40 w pair args))
    (child : Derives Γ (ForcingAtomicMonoImages.route 1 3 w pair table))
    (selected : Derives Γ (ForcingAtomicMonoImages.route 41 4 w free table))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) w raw))
    (target : Derives Γ (PureQuotationSyntax.formula entryChildMember w code))
    (nativeAt : Derives Γ (substituted w pair free two f z b raw nativeQuery))
    (entryAt : Derives Γ (substituted w table args nine j z b code childQuery)) :
    Derives Γ (.equal childQuery nativeQuery) := by
  have syntaxEq :
      ForcingAtomicMonoImages.routedQuote entryChildMemberBound entryChildMemberFree
        (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) =
        ForcingAtomicMonoImages.prefixQuote (n := 9) (k := 41) entryChildMember :=
    entry_child_member_template ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)
  refine ForcingAtomicMonoImages.compare_prefixed_queries zf entryChildMemberBound entryChildMemberFree _ _
    syntaxEq hw hz emptyTable h2 h42 h9 h41 ?_ source target nativeAt entryAt
  intro l Δ r flat zf₁ move front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have compose {i k n : Nat} {V W : Fin m}
      (pre : Derives Γ (ForcingAtomicMonoImages.route i k w V W))
      (post : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r W) flat)) :=
    ForcingAtomicMonoImages.route_compose zf₁ wt (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
  constructor
  · intro i
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => Fin.elim0 t) k) i
    · exact compose sigma (tail 40)
    · exact compose child (front 3)
  · intro i
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
    · exact compose selected (front 4)
    · exact compose carrier (tail 33)
    · simpa only [entryChildMemberFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
        compose (background h) (tail h.castSucc)

structure NativeEntryChild {m} (Γ : Context m) (w z f j b free table args G child : Fin m) where
  sigma : Fin m
  condition : Fin m
  selected : Fin m
  pair : Fin m
  two : Fin m
  raw : Fin m
  result : Fin m
  atCondition : Derives Γ (ForcingReflexiveImages.replacement w f z b free j condition selected)
  arity : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)
  operands : Derives Γ (SyntaxForestSyntax.forest 2 w (SyntaxAtomSyntax.two sigma child) pair)
  source : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder) w raw)
  query : Derives Γ (substituted w pair selected two f z b raw result)
  positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G result)
  sigmaAt : Derives Γ (ForcingAtomicMonoImages.route 0 40 w pair args)
  childAt : Derives Γ (ForcingAtomicMonoImages.route 1 3 w pair table)
  conditionAt : Derives Γ (ForcingAtomicMonoImages.route 41 4 w selected table)
  background : ProductBackground Γ w selected args
  carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w selected args)
  conditionMember : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ A head node O : Fin l,
    Derives Δ (ForcingGuardOpening.result false ForcingTargetTheory.constructibleOrder
      (r w) (r z) (r f) (r b) (r condition) (r selected) A head node O) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) O)
  conditionBelow : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ five q A head node O : Fin l,
    Derives Δ (SyntaxNumeralSyntax.numeral 5 five) → Derives Δ (StructuralListFieldSyntax.field (r w) (r table) five q) →
    Derives Δ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      (r w) (r z) (r f) (r b) q (r selected) A head node O) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) O)

def NativeEntryChild.map {m l} {Γ : Context m} {Δ : Context l} {w z f j b free table args G child : Fin m}
    (v : NativeEntryChild Γ w z f j b free table args G child) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    NativeEntryChild Δ (r w) (r z) (r f) (r j) (r b) (r free) (r table) (r args) (r G) (r child) := by
  refine ⟨r v.sigma, r v.condition, r v.selected, r v.pair, r v.two, r v.raw, r v.result,
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move v.atCondition),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move v.arity), ?_,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move v.source),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move v.query),
    of_eq (implication_rename _ _ _ _ _ _ r) (move v.positive),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move v.sigmaAt),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move v.childAt),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move v.conditionAt), v.background.map r move,
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move v.carrier), ?_, ?_⟩
  · simpa only [SyntaxAtomSyntax.two_map] using of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (move v.operands)
  · intro n Θ s zf lift
    exact v.conditionMember (s ∘ r) zf (fun hp => of_eq (rename_comp _ r s) (lift (move hp)))
  · intro n Θ s zf lift
    exact v.conditionBelow (s ∘ r) zf (fun hp => of_eq (rename_comp _ r s) (lift (move hp)))

/-- On the antecedent's [child, σ, parameters] row the source compiler reads
slots zero and one. Its literal membership is the one established by the entry. -/
theorem NativeEntryChild.at_antecedent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b free table args G child ar names one source Q : Fin m}
    (v : NativeEntryChild Γ w z f j b free table args G child) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (n1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w names z child))
    (atSigma : Derives Γ (StructuralListFieldSyntax.field w names one v.sigma))
    (program : Derives Γ (ForcingCollectionFamilyCompiler.memberProgram ForcingTargetTheory.constructibleOrder w z ar source 1))
    (query : Derives Γ (substituted w names v.selected ar f z b source Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let R := ForcingTargetTheory.constructibleOrder
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Q
  have read := ForcingCollectionFamilyCompiler.member_at_query zf R hw hz hf program query
  refine eliminate_objects zf 6 (fun r xs => ForcingCollectionFamilyCompiler.memberReadFields R (r w) (r z) (r f)
    (r b) (r names) (r v.selected) (r Q) xs 1) read out ?_
  intro l Δ r xs zf₁ move fields
  have wt := of_eq (omega_rename _ r) (move hw)
  have indexEq := SyntaxNumerals.unique zf₁ 1 _ _ (.conjL fields) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move n1))
  have childEq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt
    (SyntaxNumerals.range zf₁ 0 _ _ wt (of_eq (empty_rename _ r) (move hz))) (.conjL (.conjR fields))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atChild))
  have sigmaEq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt
    (SyntaxNumerals.range zf₁ 1 _ _ wt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move n1)))
    (StructuralListFieldSyntax.index_subst _ _ _ _ _ indexEq (.conjL (.conjR (.conjR fields))))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atSigma))
  have rest := Derives.conjR (.conjR (.conjR fields))
  have pair := ForcingAtomicMonoImages.pair_forest_subst _ _ _ _ _ _ childEq sigmaEq (.conjL (.conjR rest))
  have native := of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (move v.operands)
  rw [SyntaxAtomSyntax.two_map] at native
  have pairEq := SyntaxForests.unique zf₁ 2 _ _ _ _ wt pair native
  have sizeEq := SyntaxNumerals.unique zf₁ 2 _ _ (.conjL (.conjR (.conjR rest)))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move v.arity))
  have rawEq := PureQuotationSyntax.formula_unique zf₁ _ _ _ _ wt (.conjL rest) (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move v.source))
  have atPair := SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ pairEq (.conjR (.conjR (.conjR rest)))
  have atRaw := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ rawEq atPair
  have atNative := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ sizeEq atRaw
  have eq := SyntaxMixedFormulaOutputInduction.unique zf₁ _ _ _ _ _ _ _ _ _ _ wt
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move v.query)) atNative
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eq
    (of_eq (implication_rename _ _ _ _ _ _ r) (move v.positive))

private theorem entry_condition_at_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b nine four nil table args G cond selected A head node O : Fin m}
    (facts : IndexQuery Γ entryFacts w z j b nine table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (hn : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (emptyList : Derives Γ (termList w z z b nil)) (atFour : Derives Γ (StructuralListFieldSyntax.field w table four cond))
    (condition : Derives Γ (ForcingAtomicMonoImages.route 41 4 w selected table))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w selected args))
    (fields : ProductBackground Γ w selected args)
    (opened : Derives Γ (ForcingGuardOpening.result false ForcingTargetTheory.constructibleOrder w z f b cond selected A head node O)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  refine with_entry_member_at_r zf facts hw hz typed _ ?_
  intro l Δ r zf₁ move member
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine ForcingDensityGuards.with_direct_guard zf₁ false ForcingTargetTheory.constructibleOrder _ _ _ _ _ _ _ _ _ _
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move opened)) _ ?_
  intro n Θ s one raw D zf₂ lift num quoted forest query
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ D 0 _ (e cond) wt forest zt)) (.eqRefl _)
  have atR := route_known_fields (a := 0) (b := 4) zf₂ wt zt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h4)) headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atFour))
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm
    (entry_member_at_r_from_direct zf₂ (member.map s lift) wt zt (of_eq (termList_rename _ _ _ _ _ e) (pass emptyList))
      num (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hn))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
      atR (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass condition))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass carrier)) (fields.map e pass) quoted query)

private theorem entry_order_at_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b nine five nil table args G q selected A head node O : Fin m}
    (facts : IndexQuery Γ entryFacts w z j b nine table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (hn : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine)) (h5 : Derives Γ (SyntaxNumeralSyntax.numeral 5 five))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (emptyList : Derives Γ (termList w z z b nil)) (atFive : Derives Γ (StructuralListFieldSyntax.field w table five q))
    (condition : Derives Γ (ForcingAtomicMonoImages.route 41 4 w selected table))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w selected args))
    (fields : ProductBackground Γ w selected args)
    (opened : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder) w z f b q selected A head node O)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  refine with_entry_order zf facts hw hz typed _ ?_
  intro l Δ r zf₁ move member
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine ForcingDensityGuards.with_direct_guard zf₁ true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder) _ _ _ _ _ _ _ _ _ _
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move opened)) _ ?_
  intro n Θ s one raw D zf₂ lift num quoted forest query
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ D 0 _ (e q) wt forest zt)) (.eqRefl _)
  have atR := route_known_fields (a := 0) (b := 5) zf₂ wt zt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h5)) headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atFive))
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm
    (compare_entry_order_from_direct zf₂ (member.map s lift) wt zt (of_eq (termList_rename _ _ _ _ _ e) (pass emptyList))
      num (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hn))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
      atR (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass condition))
      (fields.map e pass) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass carrier)) quoted query)

private theorem with_native_child_pair {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b one two three four nine K free selected table args G child sigma cond : Fin m}
    (mem : IndexQuery Γ entryChildMember w z j b nine table args G)
    (facts : IndexQuery Γ entryFacts w z j b nine table args G) (typed : Derives Γ (formulaCode w G z b))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h9 : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (st : Derives Γ (SyntaxTermSyntax.term w z b sigma)) (ct : Derives Γ (SyntaxTermSyntax.term w z b child))
    (sigmaAt : Derives Γ (StructuralListFieldSyntax.field w args K sigma))
    (childAt : Derives Γ (StructuralListFieldSyntax.field w table three child))
    (conditionAt : Derives Γ (StructuralListFieldSyntax.field w table four cond))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b free j cond selected))
    (bg : ProductBackground Γ w free args) (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      NativeEntryChild Δ (r w) (r z) (r f) (r j) (r b) (r free) (r table) (r args) (r G) (r child) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let atom := ForcingAtomicCode.template false ForcingTargetTheory.constructibleOrder
  let pair := SyntaxAtomSyntax.two sigma child
  have ctx := Derives.conjL st
  have atSelected : Derives Γ (StructuralListFieldSyntax.field w selected j cond) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ update (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf)))
      (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have toCond := route_known_fields zf hw hj h4 atSelected conditionAt
  have toCarrier := ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf (40 : Fin 41) hj hf update) carrier
  have fields := bg.select zf hw hj hf update
  have nil := TypedArgumentListConstruction.nil_list zf w z z b one hw hz ctx
    (StructuralNil.at_unit zf _ _ _ hw hz (ForcingCompilerQuotation.numeral_successor zf 0 _ _ hz h1))
  refine eliminate_objects zf 1 (fun r P => (Formula.mem (P 0) (r w)).conj (SyntaxForestSyntax.forest 2 (r w) (r ∘ pair) (P 0)))
    (SyntaxForests.exists_forest zf 2 w pair hw (.conjI (SyntaxTerms.range zf _ _ _ _ hw st) (.conjI (SyntaxTerms.range zf _ _ _ _ hw ct) (.eqRefl _)))) out ?_
  intro l Δ r P zf₁ move data_
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have first := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 2 (r w) (r ∘ pair) (P 0) 0 (r z) (r sigma) wt (.conjR data_) zt)) (.eqRefl _)
  have second := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 2 (r w) (r ∘ pair) (P 0) 1 (r one) (r child) wt (.conjR data_)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)))) (.eqRefl _)
  have sigmaRoute := route_known_fields (a := 0) (b := 40) zf₁ wt zt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hK)) first
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move sigmaAt))
  have childRoute := route_known_fields (a := 1) (b := 3) zf₁ wt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h3)) second (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move childAt))
  have list := ArgumentForestTyping.list_of_forest zf₁ 2 (r w) (r two) (r z) (r b) (P 0) (r ∘ pair) wt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h2)) (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ r) (move ctx)) (.conjR data_)
    (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move st)) (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move ct)) (.eqRefl _)))
  refine eliminate_objects zf₁ 1 (fun s v => PureQuotationTypedSyntax.formulaValue atom (s (r w)) (s (r two)) (s (r f)) (v 0))
    (PureQuotationTypedFormulas.exists_typed zf₁ atom _ _ _ wt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h2))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))) (out.rename r) ?_
  intro n Θ s raw zf₂ lift quoted
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have freeAt := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (pass update))
  have run := SyntaxMixedFormulaOutputInduction.actual_exists zf₂ (e w) (s (P 0)) (e selected) (e two) (e f) (e z) (e b) (raw 0)
    (of_eq (omega_rename _ e) (pass hw)) (.conjI (.conjR quoted) (.conjI (of_eq (termList_rename _ _ _ _ _ s) (lift list)) freeAt))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 1 (fun t v => substituted (t (e w)) (t (s (P 0))) (t (e selected)) (t (e two)) (t (e f))
    (t (e z)) (t (e b)) (t (raw 0)) (v 0)) run (out.rename e) ?_
  intro d Ω t result zf₃ up query
  let g := t ∘ e
  let k := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (up (pass pr))
  have more {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (up (lift pr))
  have sRoute := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ k) (more sigmaRoute)
  have cRoute := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ k) (more childRoute)
  have pRoute := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep toCond)
  have quote := of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (up (.conjL quoted))
  let old := mem.map g keep
  have same := compare_entry_child_member_queries zf₃ (of_eq (omega_rename _ g) (keep hw)) (of_eq (empty_rename _ g) (keep hz))
    (of_eq (termList_rename _ _ _ _ _ g) (keep nil)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h9))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hj)) sRoute cRoute pRoute (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep toCarrier))
    (fields.map g keep) quote old.quote query old.query
  have firstForest : Derives Δ (SyntaxForestSyntax.forest 2 (r w) (SyntaxAtomSyntax.two (r sigma) (r child)) (P 0)) := by
    simpa only [pair, Function.comp_def, SyntaxAtomSyntax.two_map] using Derives.conjR data_
  have lastForest := of_eq (SyntaxForestSyntax.forest_rename 2 (r w) _ (P 0) k) (more firstForest)
  rw [SyntaxAtomSyntax.two_map] at lastForest
  apply of_eq (rename_comp out e t).symm
  refine use g zf₃ keep ⟨g sigma, g cond, g selected, k (P 0), g two, t (raw 0), result 0,
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ g) (keep update),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h2), lastForest,
    quote, query, ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same old.positive, sRoute, cRoute, pRoute,
    fields.map g keep, of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep toCarrier), ?_, ?_⟩
  · intro h Λ u zf₄ last A head node O opened
    let lastMap := u ∘ g
    have send {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J g u) (last (keep pr))
    exact entry_condition_at_opening zf₄ (facts.map lastMap send) (of_eq (omega_rename _ lastMap) (send hw))
      (of_eq (empty_rename _ lastMap) (send hz)) (of_eq (formulaCode_rename _ _ _ _ lastMap) (send typed))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send h9)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send h4))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send hj))
      (of_eq (termList_rename _ _ _ _ _ lastMap) (send nil)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ lastMap) (send conditionAt))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ lastMap) (send toCond))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ lastMap) (send toCarrier)) (fields.map lastMap send) opened
  · intro h Λ u zf₄ last five q A head node O h5 atQ opened
    let lastMap := u ∘ g
    have send {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J g u) (last (keep pr))
    exact entry_order_at_opening zf₄ (facts.map lastMap send) (of_eq (omega_rename _ lastMap) (send hw))
      (of_eq (empty_rename _ lastMap) (send hz)) (of_eq (formulaCode_rename _ _ _ _ lastMap) (send typed))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send h9)) h5
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ lastMap) (send hj))
      (of_eq (termList_rename _ _ _ _ _ lastMap) (send nil)) atQ
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ lastMap) (send toCond))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ lastMap) (send toCarrier)) (fields.map lastMap send) opened

theorem with_native_entry_child {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b one two three four nine K free table args G child : Fin m}
    (mem : IndexQuery Γ entryChildMember w z j b nine table args G)
    (facts : IndexQuery Γ entryFacts w z j b nine table args G) (typed : Derives Γ (formulaCode w G z b))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h9 : Derives Γ (SyntaxNumeralSyntax.numeral 9 nine)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (st : Derives Γ (termList w f z b free)) (ct : Derives Γ (SyntaxTermSyntax.term w z b child))
    (childAt : Derives Γ (StructuralListFieldSyntax.field w table three child))
    (bg : ProductBackground Γ w free args) (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      NativeEntryChild Δ (r w) (r z) (r f) (r j) (r b) (r free) (r table) (r args) (r G) (r child) → Derives Δ (out.rename r)) : Derives Γ out := by
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ mem.query)
  refine with_typed_table_field zf hw (.conjR lists) (SyntaxNumerals.less zf 40 41 (by decide) _ _ hK hj) out ?_
  intro l Δ r sigma zf₁ move sigmaAt sigmaTerm
  refine with_typed_table_field zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (termList_rename _ _ _ _ _ r) (move (.conjL lists)))
    (move (SyntaxNumerals.less zf 4 9 (by decide) _ _ h4 h9)) (out.rename r) ?_
  intro n Θ s cond zf₂ lift condAt condTerm
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have step_ := ForcingReflexiveImages.exists_replacement zf₂ (e w) (e f) (e z) (e b) (e free) (e j) cond
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (termList_rename _ _ _ _ _ e) (pass st)) condTerm
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 1 (fun t v => ForcingReflexiveImages.replacement (t (e w)) (t (e f)) (t (e z)) (t (e b))
    (t (e free)) (t (e j)) (t cond) (v 0)) step_ (out.rename e) ?_
  intro d Ω t v zf₃ up update
  let g := t ∘ e
  let k := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (up (pass pr))
  have more {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (up (lift pr))
  have num {n : Nat} {i : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral n i)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h)
  apply of_eq (rename_comp out e t).symm
  refine with_native_child_pair zf₃ (mem.map g keep) (facts.map g keep) (of_eq (formulaCode_rename _ _ _ _ g) (keep typed)) (of_eq (omega_rename _ g) (keep hw)) (of_eq (empty_rename _ g) (keep hz))
    (num h1) (num h2) (num h3) (num h4) (num h9) (num hK) (num hj) (num hf)
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ k) (more sigmaTerm)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ g) (keep ct))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ k) (more sigmaAt)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ g) (keep childAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (up condAt)) update (bg.map g keep)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep carrier)) (out.rename g) ?_
  intro h Λ u zf₄ last actual
  exact of_eq (rename_comp out g u).symm (use (u ∘ g) zf₄ (fun pr => of_eq (rename_comp _ g u) (last (keep pr))) actual)

private theorem with_entry_facts {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b)) (root : IndexQuery Γ entryFactsAtTerms w z j b a T S G)
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ entryFacts (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ entryChildDomain (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ entryChildMember (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
      IndexQuery Δ entryAtStronger (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) → Derives Δ (out.rename r)) : Derives Γ out := by
  let whole : IndexQuery Γ (.conj entryFacts entryTail) w z j b a T S G := root
  refine whole.split zf hw hz typed out ?_
  intro l Δ r zf₁ move facts tail
  let children : IndexQuery Δ (.conj entryChildDomain entryChildCases) _ _ _ _ _ _ _ _ := tail
  refine children.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (out.rename r) ?_
  intro k Θ t zf₂ lift domain cases_
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (lift (move h))
  let laws : IndexQuery Θ (.conj entryChildMember entryAtStronger) _ _ _ _ _ _ _ _ := cases_
  apply of_eq (rename_comp out r t).symm
  refine laws.split zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (out.rename e) ?_
  intro n Ξ u zf₃ step mem law
  let f := u ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e u) (step (pass h))
  exact of_eq (rename_comp out e u).symm (use f zf₃ keep ((facts.map t lift).map u step) (domain.map u step) mem law)

/-- The child in slot three and its original entry facts, all at the final table. -/
abbrev AtEntryChild {m} (Γ : Context m) (w z j b a T S G three Bot : Fin m)
    (closeAt : ∀ {l}, Context l → (Fin m → Fin l) → Fin l → Prop := fun Δ r _ =>
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (StructuralListFieldSyntax.field (r w) (r T) (r three) child) →
    Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) child) →
    Derives Δ (SyntaxNumeralSyntax.numeral 9 (r a)) →
    IndexQuery Δ entryFacts (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
    IndexQuery Δ entryChildDomain (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
    IndexQuery Δ entryChildMember (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
    IndexQuery Δ entryAtStronger (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) →
    closeAt Δ r child

theorem product_entry_from_child {m} {Γ : Context m} {w z j b a T args G x p q Bot : Fin m}
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (finish : AtProductEntry Γ w z j b a T args G x p q Bot (atIndex := fun Θ _ w z j b a T S G three bot => AtEntryChild Θ w z j b a T S G three bot)) :
    AtProductEntry Γ w z j b a T args G x p q Bot := by
  intro l Δ r a₁ a₂ tx tp zf move cx cp c succ₂ succ₃ d Θ s zf₁ lift v before
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move width)
  have two := SyntaxNumeralSyntax.intro_succ 1 _ _ one succ₂
  have three := SyntaxNumeralSyntax.intro_succ 2 _ _ two succ₃
  let out := implication (OriginalAxiomCodeTest.test false) (s (r w)) (s (r z)) v.index.scope v.index.guard.localGuard (s (r Bot))
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.index.opened
  let root : IndexQuery Θ entryFactsAtTerms _ _ _ _ _ _ _ _ :=
    ⟨v.index.matrix, v.index.outputs 8, v.index.quote, read.query, v.index.guard.propertyProof⟩
  have wt := Derives.conjL (.conjL v.index.opened)
  have zt := Derives.conjL (.conjR (.conjL v.index.opened))
  have nine := v.arity before
  have inside := SyntaxNumerals.less zf₁ 3 9 (by decide) _ _ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift three)) nine
  have table := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ read.query))
  refine v.with_child zf₁ before (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift two)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift three)) out ?_
  intro n Ω t label edge child zf₂ up _ _ _ actual
  have term := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (of_eq (termList_rename _ _ _ _ _ t) (up table)) (up inside) actual
  refine with_entry_facts zf₂ (of_eq (omega_rename _ t) (up wt)) (of_eq (empty_rename _ t) (up zt))
    (of_eq (formulaCode_rename _ _ _ _ t) (up v.index.guard.typed)) (root.map t up) (out.rename t) ?_
  intro k Λ u zf₃ step facts dom mem law
  let e := u ∘ t
  have pass {F : Formula d} (pr : Derives Θ F) := of_eq (rename_comp F t u) (step (up pr))
  apply of_eq (rename_comp out t u).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact finish r a₁ a₂ tx tp zf move cx cp c succ₂ succ₃ s zf₁ lift v before e (u child) zf₃ pass (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (step actual))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ u) (step term)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass nine)) facts dom mem law

theorem EntryWitnesses.at_stronger {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S raw result G s : Fin m} (v : EntryWitnesses Γ w z j b a T S raw result G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 4 a)) (st : Derives Γ (SyntaxTermSyntax.term w z v.index.scope s)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 9 (r v.index.next)) →
      IndexQuery Δ entryFacts (r w) (r z) (r j) (r v.index.scope) (r v.index.next)
        (r (v.index.outputs 7)) (r (v.index.images 9)) (r v.index.guard.localGuard) →
      IndexQuery Δ entryChildDomain (r w) (r z) (r j) (r v.index.scope) (r v.index.next)
        (r (v.index.outputs 7)) (r (v.index.images 9)) (r v.index.guard.localGuard) →
      IndexQuery Δ entryChildMember (r w) (r z) (r j) (r v.index.scope) (r v.index.next)
        (r (v.index.outputs 7)) (r (v.index.images 9)) (r v.index.guard.localGuard) →
      OrbitClause strongerGuard strongerOutput Δ (r w) (r z) (r j) (r v.index.scope) (r v.index.next)
        (r (v.index.outputs 7)) (r (v.index.images 9)) (r v.index.guard.localGuard) (r s) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.index.opened
  let root : IndexQuery Γ (.conj entryFacts entryTail) w z j v.index.scope v.index.next
      (v.index.outputs 7) (v.index.images 9) v.index.guard.localGuard :=
    ⟨v.index.matrix, v.index.outputs 8, v.index.quote, read.query, v.index.guard.propertyProof⟩
  refine with_entry_facts zf hw hz v.index.guard.typed root out ?_
  intro n Ξ f zf₃ keep facts domain mem law
  have shape : entryAtStronger = .forallE .set (.imp strongerGuard strongerOutput) := rfl
  refine with_orbit_clause strongerGuard strongerOutput zf₃ (of_eq (omega_rename _ f) (keep hw))
    (of_eq (empty_rename _ f) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ f) (keep v.index.guard.typed))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ f) (keep st)) (shape ▸ law.quote) law.query law.positive (out.rename f) ?_
  intro d Λ y zf₄ up clause
  exact of_eq (rename_comp out f y).symm (use (y ∘ f) zf₄ (fun h => of_eq (rename_comp _ f y) (up (keep h)))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (y ∘ f)) (of_eq (rename_comp _ f y) (up (keep (v.arity arity)))))
    (facts.map y up) (domain.map y up) (mem.map y up) clause)

private def strongerCarrier := andSide strongerGuard false
private def strongerOrder := andSide strongerGuard true

private def strongerOrderBody (R : Formula 42) : Formula 51 :=
  ReplacementPredicates.rel R (fun i : Fin 40 => old 10 i.castSucc)
    (Fin.last 50) (old 5 (Fin.last 45))

private def strongerOrderQuote (R : Formula 42) :=
  Syntax.formula (entryVariables 41 10) (strongerOrderBody R)

private def strongerOrderProjection (R : Formula 42) (H : Formula 41) :=
  let body := ForcingCollectionEntry.denseIndexFor R H
  let witnesses := impSide (allBody (allBody (allBody (quotedMatrix body)))) true
  let outputs := exBody (exBody (exBody (exBody (exBody witnesses))))
  let law := andSide (andSide (andSide outputs true) true) true
  andSide (impSide (allBody law) false) true

private theorem stronger_order_projection (R : Formula 42) (H : Formula 41) :
    strongerOrderProjection R H = strongerOrderQuote R := by
  simp only [strongerOrderProjection, quotedMatrix, allBody_quote, exBody_quote, right_quote, ante_quote, side_quote, strongerOrderQuote]
  apply congrArg (fun F => Syntax.formula (entryVariables 41 10) F)
  rfl

private def strongerReverseBound : Fin 1 → Fin 51 := fun _ => 5

private def strongerReverseFree : Fin 42 → Fin 51 :=
  Fin.lastCases 0 (Fin.lastCases 43 (fun i : Fin 40 => i.castSucc.addNat 10))

private theorem stronger_reverse_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote strongerReverseBound strongerReverseFree
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
      ForcingAtomicMonoImages.prefixQuote (strongerOrderQuote R) := by
  have reversed : ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder R) =
      ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc)
        (Fin.last 41).castSucc (Fin.last 42) :=
    ForcingExistGuardsCode.reverse_relation R _ _ _
  rw [ForcingGuardCode.template_source, reversed, strongerOrderQuote, strongerOrderBody]
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_castSucc, Fin.lastCases_last, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
    strongerReverseBound, strongerReverseFree]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

/-- Compare the actual order leaf with the native reverse guard at r, s. -/
theorem stronger_order_from_direct {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b one ten f j nil D F T U raw code Old New G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h10 : Derives Γ (SyntaxNumeralSyntax.numeral 10 ten))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (atR : Derives Γ (ForcingAtomicMonoImages.route 0 5 w D T))
    (atS : Derives Γ (ForcingAtomicMonoImages.route 41 0 w F T))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) w raw))
    (leaf : Derives Γ (PureQuotationSyntax.formula strongerOrder w code))
    (atOld : Derives Γ (substituted w D F one f z b raw Old))
    (atNew : Derives Γ (substituted w T U ten j z b code New))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Old)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G New) := by
  have shape : strongerOrder = strongerOrderQuote ForcingTargetTheory.constructibleOrder :=
    stronger_order_projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
  have target := of_eq (congrArg (fun Q => PureQuotationSyntax.formula Q w code) shape) leaf
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf strongerReverseBound strongerReverseFree _ _
    (stronger_reverse_quote ForcingTargetTheory.constructibleOrder) hw hz emptyTable h1 h42 h10 h41
    (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have compose {i k n : Nat} {A B : Fin m}
          (p : Derives Γ (ForcingAtomicMonoImages.route i k w A B))
          (q : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r B) flat)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)) q
      constructor
      · intro i
        refine Fin.cases ?_ (fun u => Fin.elim0 u) i
        exact compose atR (front 5)
      · intro i
        refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
        · exact compose atS (front 0)
        · exact compose carrier (tail 33)
        · simpa only [strongerReverseFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
            compose (background h) (tail h.castSucc))
    quote target atOld atNew
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same) positive

private def returnedOrderBody (R : Formula 42) : Formula 55 :=
  ReplacementPredicates.rel R (fun i : Fin 40 => old 14 i.castSucc) (Fin.last 54) (old 10 (Fin.last 44))

private def returnedOrderQuote (R : Formula 42) := Syntax.formula (entryVariables 41 14) (returnedOrderBody R)

private theorem returned_below_source (order : Formula 42) (domain : Formula 41) (initial : Formula 52) :
    let witness := fixedIndexWitness (ForcingCollectionEntry.denseWithInitial order domain initial)
    let geometry := andSide (andSide (andSide (andSide witness true) true) true) true
    andSide (impSide (allBody (allBody (allBody geometry))) true) false = returnedOrderQuote order := by
  dsimp only
  simp only [fixedIndexWitness, quotedMatrix, allBody_quote, exBody_quote, right_quote, side_quote, returnedOrderQuote]
  apply congrArg (fun body => Syntax.formula (entryVariables 41 14) body)
  simp only [ForcingCollectionEntry.denseWithInitial, ForcingCollectionEntry.outputs, ForcingCollectionEntry.strongerIndex,
    ForcingCollectionEntry.returnedGeometry, sourceAll, sourceExists, sourceRight, sourceSide, ↓reduceIte]
  rfl

private theorem returned_below_projection : indexBelow = returnedOrderQuote ForcingTargetTheory.constructibleOrder :=
  returned_below_source ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
    (ForcingCollectionEntry.initialIndexAt ForcingTargetTheory.constructibleNameDomain)

private def returnedReverseBound : Fin 1 → Fin 55 := fun _ => 10

private def returnedReverseFree : Fin 42 → Fin 55 :=
  Fin.lastCases 0 (Fin.lastCases 47 (fun i : Fin 40 => i.castSucc.addNat 14))

private theorem returned_reverse_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote returnedReverseBound returnedReverseFree
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
      ForcingAtomicMonoImages.prefixQuote (returnedOrderQuote R) := by
  have reversed : ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder R) =
      ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc)
        (Fin.last 41).castSucc (Fin.last 42) :=
    ForcingExistGuardsCode.reverse_relation R _ _ _
  rw [ForcingGuardCode.template_source, reversed, returnedOrderQuote, returnedOrderBody]
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_castSucc, Fin.lastCases_last, entryVariables_old,
    YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
    returnedReverseBound, returnedReverseFree]
  all_goals try simp only [old, entryVariables, Syntax.lift, Fin.lastCases_castSucc, Fin.lastCases_last,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
  all_goals rfl

/-- Transfer the returned index order to the reverse guard of the original rejected existential. -/
theorem returned_order_from_direct {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b one fourteen f j nil D F T U raw Order G : Fin m}
    (entry : IndexQuery Γ indexBelow w z j b fourteen T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h14 : Derives Γ (SyntaxNumeralSyntax.numeral 14 fourteen))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (atQ : Derives Γ (ForcingAtomicMonoImages.route 0 10 w D T))
    (atR : Derives Γ (ForcingAtomicMonoImages.route 41 0 w F T))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (source : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) w raw))
    (atOrder : Derives Γ (substituted w D F one f z b raw Order)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Order) := by
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf returnedReverseBound returnedReverseFree _ _
    (returned_reverse_quote ForcingTargetTheory.constructibleOrder) hw hz emptyTable h1 h42 h14 h41
    (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have compose {i k n : Nat} {A B : Fin m}
          (p : Derives Γ (ForcingAtomicMonoImages.route i k w A B))
          (q : Derives Δ (ForcingAtomicMonoImages.route k n (r w) (r B) flat)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)) q
      constructor
      · intro i
        refine Fin.cases ?_ (fun u => Fin.elim0 u) i
        exact compose atQ (front 10)
      · intro i
        refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
        · exact compose atR (front 0)
        · exact compose carrier (tail 33)
        · simpa only [returnedReverseFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat, Nat.add_comm] using
            compose (background h) (tail h.castSucc))
    source (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w entry.raw) returned_below_projection) entry.quote) atOrder entry.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same entry.positive

/-- Rebuild the existential order leaf from the actual returned condition and the original bound head. -/
theorem returned_order_at_cons {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j selected b fourteen ten nil table args G p q names free Rr A B raw O : Fin m}
    (below : IndexQuery Γ indexBelow w z j b fourteen table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hs : Derives Γ (SyntaxNumeralSyntax.numeral 41 selected)) (h14 : Derives Γ (SyntaxNumeralSyntax.numeral 14 fourteen))
    (h10 : Derives Γ (SyntaxNumeralSyntax.numeral 10 ten)) (emptyList : Derives Γ (termList w z z b nil))
    (pAt : Derives Γ (StructuralListFieldSyntax.field w table z p)) (qAt : Derives Γ (StructuralListFieldSyntax.field w table ten q))
    (headAt : Derives Γ (StructuralListFieldSyntax.field w names z q)) (zeroIn : Derives Γ (.mem z A))
    (typed : Derives Γ (SyntaxTermSyntax.term w z b p)) (namesAt : Derives Γ (termList w A z b names))
    (cell : Derives Γ (StructuralListSyntax.consCode w p names Rr))
    (fields : ProductBackground Γ w free args) (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w free args))
    (compiled : Derives Γ (ForcingExistGuardsCode.compiled ForcingTargetTheory.constructibleOrder w A B f selected raw))
    (query : Derives Γ (substituted w Rr free B f z b raw O)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G O
  have freeType := Derives.conjR (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))
  refine eliminate_objects zf 1 (fun r v => ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r free) (r selected) (r p) (v 0))
    (ForcingReflexiveImages.exists_replacement zf _ _ _ _ _ _ _ hw freeType typed) out ?_
  intro l Δ r F zf₁ move update
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have num {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move pr)
  have selAt := Derives.impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ (r selected) (r p) update
    (SyntaxNumerals.less zf₁ 41 42 (by decide) _ _ (num hs) (num hf)))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have atP := route_known_fields (a := 41) (b := 0) zf₁ wt (num hs) zt selAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move pAt))
  have runtime := (fields.map r move).select zf₁ wt (num hs) (num hf) update
  have atCarrier := ForcingAtomicMonoImages.route_compose zf₁ wt (route_before_condition zf₁ (40 : Fin 41) (num hs) (num hf) update)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move carrier))
  refine ForcingExistOrderOpening.with_prefixed_guard zf₁ ForcingTargetTheory.constructibleOrder _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    wt zt (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move typed)) (of_eq (termList_rename _ _ _ _ _ r) (move namesAt))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cell)) (move zeroIn)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move headAt)) update
    (of_eq (ForcingExistGuardsCode.compiled_rename _ _ _ _ _ _ _ r) (move compiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)) (out.rename r) ?_
  intro n Θ s head node zf₂ lift opened
  refine ForcingDensityGuards.with_direct_guard zf₂ true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
    _ _ _ _ _ _ _ _ _ _ opened ((out.rename r).rename s) ?_
  intro k Ξ t one code D zf₃ step h1 quoted forest direct
  let u := t ∘ s
  let e := u ∘ r
  have fromSelected {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J s t) (step (lift pr))
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r u) (fromSelected (move pr))
  have wt₃ := of_eq (omega_rename _ e) (keep hw)
  have zt₃ := of_eq (empty_rename _ e) (keep hz)
  have qField := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₃ 1 _ _ D 0 _ (e q) wt₃ forest zt₃)) (.eqRefl _)
  have qRoute := route_known_fields (a := 0) (b := 10) zf₃ wt₃ zt₃ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep h10)) qField
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (keep qAt))
  apply of_eq (rename_comp (out.rename r) s t).symm
  apply of_eq (rename_comp out r u).symm
  exact of_eq (implication_rename _ _ _ _ _ _ e).symm (returned_order_from_direct zf₃ (below.map e keep) wt₃ zt₃
    (of_eq (termList_rename _ _ _ _ _ e) (keep emptyList)) h1 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep h14))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hj))
    qRoute (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (fromSelected atP)) (runtime.map u fromSelected)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (fromSelected atCarrier)) quoted direct)

private theorem stronger_carrier_tree :
    PureSyntaxQuotation.formulaTree strongerCarrier = PureSyntaxQuotation.formulaTree entryInputCarrier := by
  have projection (R : Formula 42) (H : Formula 41) :
      let body := ForcingCollectionEntry.denseIndexFor R H
      let ws := impSide (allBody (allBody (allBody (quotedMatrix body)))) true
      let facts := exBody (exBody (exBody (exBody (exBody ws))))
      let law := andSide (andSide (andSide facts true) true) true
      andSide (impSide (allBody law) false) false =
        Syntax.formula (entryVariables 41 10) (.mem (Fin.last 50) (old 10 (33 : Fin 41))) := by
    dsimp only
    simp only [quotedMatrix, allBody_quote, exBody_quote, right_quote, ante_quote, side_quote]
    apply congrArg (fun F => Syntax.formula (entryVariables 41 10) F)
    rfl
  have shape : strongerCarrier = Syntax.formula (entryVariables 41 10) (.mem (Fin.last 50) (old 10 (33 : Fin 41))) :=
    projection ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
  rw [shape, entry_carrier_tree]
  simp only [Syntax.formula, entryVariables_old]
  simp only [entryVariables, Syntax.lift, Fin.lastCases_last]
  rfl

/-- Supply the two conjuncts of the stronger-condition test from the native
membership and reverse-order queries on the same condition. -/
theorem OrbitClause.admit_stronger_from_condition {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T U G s one f nil D F pos P M raw Q : Fin m}
    (c : OrbitClause strongerGuard strongerOutput Γ w z j b a T U G s)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 9 a)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 pos)) (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hNil : Derives Γ (termList w z z b nil))
    (atP : Derives Γ (StructuralListFieldSyntax.field w U pos P))
    (atR : Derives Γ (ForcingAtomicMonoImages.route 0 5 w D c.table))
    (atS : Derives Γ (ForcingAtomicMonoImages.route 41 0 w F c.table))
    (background : ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w F U))
    (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w F U))
    (member : Derives Γ (ForcingMemberGuardOpening.result w s P M))
    (memberRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G M))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) w raw))
    (orderAt : Derives Γ (substituted w D F one f z b raw Q))
    (orderRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante) := by
  let test := OriginalAxiomCodeTest.test false
  let out := implication test w z b G c.ante
  have shape : strongerGuard = .conj strongerCarrier strongerOrder := rfl
  have atZero := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  have ten := SyntaxNumeralSyntax.intro_succ 9 _ _ arity c.succ_
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false strongerCarrier strongerOrder
    _ _ _ _ _ _ _ _ _ hw (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w c.rawA) shape) c.left)
    (.conjL (.conjR c.parts)) out ?_
  intro l Δ r x y X Y zf₁ move left right parts
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have num {k : Nat} {n : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral k n)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h)
  have eqTree := congrArg (fun tr => OriginalTreeQuotationSyntax.tree tr (r w) x) stronger_carrier_tree
  have pM := entry_carrier_from_member zf₁ wt zt (num h33)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atZero))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atP))
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ r) (move member))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move memberRoot)) (of_eq eqTree left) (.conjL (.conjR parts))
  have pO := stronger_order_from_direct zf₁ wt zt (of_eq (termList_rename _ _ _ _ _ r) (move hNil))
    (num h1) (num ten) (num h42) (num h41)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move atR))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move atS))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (background i)))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move carrier))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote)) right
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move orderAt)) (.conjR (.conjR parts))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move orderRoot))
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  exact ForcingProofContext.join zf₁ test _ _ _ _ _ _ _ wt zt (of_eq (formulaCode_rename _ _ _ _ r) (move typed))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR parts)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR parts))) (.conjL parts) pM pO

/-- Compare the literal condition tests from the opened existential with the
entry at the same s. The free update stores s, while the singleton still
contains the prior condition selected by the parent. -/
theorem OrbitClause.admit_opened_entry {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T U G s base old f nil one four five n33 n40 D F P M raw Q : Fin m}
    (c : OrbitClause strongerGuard strongerOutput Γ w z j b a T U G s)
    (entry : EntryAssignment Γ w base T U)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 9 a)) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four)) (h5 : Derives Γ (SyntaxNumeralSyntax.numeral 5 five))
    (h33 : Derives Γ (SyntaxNumeralSyntax.numeral 33 n33)) (h40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 n40))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyList : Derives Γ (termList w z z b nil))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w base n40 P))
    (atOld : Derives Γ (StructuralListFieldSyntax.field w base j old))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b base j s F))
    (singleton : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => old) D))
    (member : Derives Γ (ForcingMemberGuardOpening.result w s P M))
    (memberRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G M))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) w raw))
    (orderAt : Derives Γ (substituted w D F one f z b raw Q))
    (orderRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante) := by
  have dstOld := ForcingAtomicMonoImages.use_route 41 4 w base T j four old entry.condition hj h4 atOld
  have oldNext := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw c.termNat c.sourceTableNat
    (SyntaxNumerals.range zf 4 _ _ hw h4) (ForcingCompilerQuotation.numeral_successor zf 4 _ _ h4 h5) c.cons dstOld
  have oldHead := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf 1 _ _ D 0 z old hw singleton hz)) (.eqRefl _)
  have sHead := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  have atS := Derives.impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ j s update
    (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  exact c.admit_stronger_from_condition zf hw hz typed arity h1 h33 hj hf emptyList
    (ForcingAtomicMonoImages.use_route 40 33 w base U n40 n33 P entry.carrier h40 h33 atCarrier)
    (route_known_fields zf hw hz h5 oldHead oldNext) (route_known_fields zf hw hj hz atS sHead)
    (entry.background.select zf hw hj hf update)
    (ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf (40 : Fin 41) hj hf update) entry.carrier)
    member memberRoot quote orderAt orderRoot

theorem OrbitClause.admit_from_openings {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T U G s base old f nil K A B head node M F hO nO Q : Fin m}
    (c : OrbitClause strongerGuard strongerOutput Γ w z j b a T U G s) (entry : EntryAssignment Γ w base T U)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 9 a)) (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyList : Derives Γ (termList w z z b nil)) (atOld : Derives Γ (StructuralListFieldSyntax.field w base j old))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b base j s F))
    (mem : Derives Γ (ForcingGuardOpening.result false ForcingTargetTheory.constructibleOrder w z f b s base B head node M))
    (ord : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      w z f b old F A hO nO Q))
    (pM : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G M))
    (pO : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G c.ante
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r base) (r K) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw (SyntaxNumerals.range zf 40 _ _ hw hk)) out ?_
  intro l Δ r carrier zf₁ move atP
  have wt := of_eq (omega_rename _ r) (move hw)
  have member := ForcingDensityGuards.read_opened_member zf₁ ForcingTargetTheory.constructibleOrder _ _ _ _ _ _ _ _ _ _ _ _
    wt (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hk)) (.conjR atP)
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move mem))
  refine ForcingDensityGuards.with_direct_guard zf₁ true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
    _ _ _ _ _ _ _ _ _ _ (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move ord)) (out.rename r) ?_
  intro n Θ t one raw D zf₂ up h1 quote forest orderAt
  let e := t ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r t) (up (move pr))
  have wt₂ := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r t).symm
  refine eliminate_objects zf₂ 1 (fun u v => (Formula.mem (v 0) (u (e w))).conj (SyntaxNumeralSyntax.numeral 4 (v 0)))
    (SyntaxNumerals.exists_numeral zf₂ 4 _ wt₂) (out.rename e) ?_
  intro k Ξ u four zf₃ send n4
  have wt₃ := of_eq (omega_rename _ u) (send wt₂)
  refine eliminate_objects zf₃ 1 (fun v x => (Formula.mem (x 0) (v (u (e w)))).conj (SyntaxNumeralSyntax.numeral 5 (x 0)))
    (SyntaxNumerals.exists_numeral zf₃ 5 _ wt₃) ((out.rename e).rename u) ?_
  intro dim Ω v five zf₄ carry n5
  have wt₄ := of_eq (omega_rename _ v) (carry wt₃)
  refine eliminate_objects zf₄ 1 (fun y x => (Formula.mem (x 0) (y (v (u (e w))))).conj (SyntaxNumeralSyntax.numeral 33 (x 0)))
    (SyntaxNumerals.exists_numeral zf₄ 33 _ wt₄) (((out.rename e).rename u).rename v) ?_
  intro dim' Λ y pos zf₅ lift n33
  let g := y ∘ v ∘ u
  let fwd := g ∘ e
  have advance {J : Formula n} (pr : Derives Θ J) := of_eq (rename_comp J u (y ∘ v))
    (of_eq (rename_comp (J.rename u) v y) (lift (carry (send pr))))
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e g) (advance (pass pr))
  have fromP {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J t g) (advance (up pr))
  have num {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ fwd) (keep pr)
  apply of_eq (rename_comp ((out.rename e).rename u) v y).symm
  apply of_eq (rename_comp (out.rename e) u (y ∘ v)).symm
  apply of_eq (rename_comp out e g).symm
  apply of_eq (implication_rename _ _ _ _ _ _ fwd).symm
  exact (c.map fwd keep).admit_opened_entry zf₅ (entry.map fwd keep) (of_eq (omega_rename _ fwd) (keep hw))
    (of_eq (empty_rename _ fwd) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ fwd) (keep typed)) (num arity)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (advance h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (y ∘ v)) (of_eq (rename_comp _ v y) (lift (carry (.conjR n4)))))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ y) (lift (.conjR n5))) (.conjR n33) (num hk) (num hj) (num hf)
    (of_eq (termList_rename _ _ _ _ _ fwd) (keep emptyList))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (g ∘ t)) (fromP (.conjR atP)))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ fwd) (keep atOld))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ fwd) (keep update))
    (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ g) (advance forest))
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ (g ∘ t)) (fromP member))
    (of_eq (implication_rename _ _ _ _ _ _ fwd) (keep pM))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ g) (advance quote))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ g) (advance orderAt))
    (of_eq (implication_rename _ _ _ _ _ _ fwd) (keep pO))

abbrev AtFixedEntry {m} {Γ : Context m} {w z j b a T S G s : Fin m}
(c : OrbitClause strongerGuard strongerOutput Γ w z j b a T S G s) (Bot three five : Fin m)
    (close : ∀ {l}, Context l → (Fin m → Fin l) → Fin l → (Fin 10 → Fin l) → Fin l → Fin l → Fin l → Fin l → Fin l → Prop :=
      fun Δ r scope _ localG _ _ _ _ => Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) scope localG (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (eqCode eqResult exCode exResult : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula entryEquality (r w) eqCode) →
      Derives Δ (substituted (r w) (r c.table) (r S) (r c.next) (r j) (r z) (r b) eqCode eqResult) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) eqResult) →
      ∀ v : QuotedWitness indexWitness Δ (r w) (r z) (r j) (r b) (r c.next) (r c.table) (r S) exCode exResult (r G),
        IndexQuery Δ indexMember (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ indexLaw (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ initialIndexLaw (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        IndexQuery Δ indexGeometry (r w) (r z) (r j) v.scope v.next (v.outputs 7) (v.images 9) v.guard.localGuard →
        ∀ condition child, FixedIndexFields Δ (r w) (r z) (v.outputs 7) v.one (r five) v.term condition child →
        Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (v.images 2) (v.images 3) (r z) (r b) (r z) v.scope (r s) condition) →
        (∀ old, Derives Δ (StructuralListFieldSyntax.field (r w) (r T) (r three) old) →
          Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (v.images 2) (v.images 3) (r z) (r b) (r z) v.scope old child)) →
        close Δ r v.scope v.images v.guard.localGuard v.one v.term condition child

/-- For an actual s admitted by the entry, project its forced equality and
    eliminate the fixed index on exactly the same condition table. -/
theorem OrbitClause.refute_at_stronger_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b a T S G s Bot three four five : Fin m} (c : OrbitClause strongerGuard strongerOutput Γ w z j b a T S G s)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 9 a)) (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h5 : Derives Γ (SyntaxNumeralSyntax.numeral 5 five))
    (admitted : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante))
    (use : AtFixedEntry c Bot three five) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let pair : OrbitClause strongerGuard (.conj entryEquality (andSide strongerOutput true)) Γ w z j b a T S G s := c
  refine pair.with_guarded_pair zf hw hz typed admitted _ ?_
  intro l Δ r x y X Y zf₁ move equality existential data_ left right
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine refute_at_fixed_index zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move typed)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    existential (.conjR (.conjR data_)) right ?_
  intro d Ξ t zf₂ lift v member law initial geometry
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (lift (move h))
  have atCondition := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  have base := Derives.conjL v.opened
  have h1 := SyntaxNumeralSyntax.intro_succ 0 _ _ (Derives.conjL (.conjR base)) (.conjL (.conjR (.conjR (.conjR base))))
  let out := implication (OriginalAxiomCodeTest.test false) (e w) (e z) v.scope v.guard.localGuard (e Bot)
  refine v.with_seed_fields zf₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass (SyntaxNumeralSyntax.intro_succ 9 _ _ arity c.succ_))) h1
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h4)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h5)) out ?_
  intro n Θ u condition child zf₃ step fields pOrigin childOrigin
  let f := u ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e u) (step (pass h))
  have carry {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F t u) (step (lift h))
  refine of_eq (implication_rename _ _ _ _ _ _ u).symm (use f (u (t x)) (u (t X)) (u (t y)) (u (t Y)) zf₃ keep
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ (u ∘ t)) (carry equality))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (u ∘ t)) (carry (.conjL (.conjR data_))))
    (of_eq (implication_rename _ _ _ _ _ _ (u ∘ t)) (carry left)) (v.map u step)
    (member.map u step) (law.map u step) (initial.map u step) (geometry.map u step) condition child fields
    (pOrigin (f s) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ f) (keep atCondition))) ?_)
  intro old atChild
  exact childOrigin old (StructuralListFieldCons.successor_backward zf₃ _ _ _ _ _ _ _
    (of_eq (omega_rename _ f) (keep hw)) (keep c.termNat) (keep c.sourceTableNat) (keep (SyntaxNumerals.range zf 3 _ _ hw h3))
    (of_eq (successor_rename _ _ f) (keep (ForcingCompilerQuotation.numeral_successor zf 3 _ _ h3 h4)))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ f) (keep c.cons)) atChild)


/-- The narrow parameter table uses the actual renaming maps of the wider assignment. -/
def raisedParameters {m} (w n z b B params nil I J wide : Fin m) : Formula m :=
  existsMany 10 ((ForcingWeakenedImages.data (old 10 w) (old 10 n) (old 10 z) (old 10 z) (old 10 b)
    (old 10 B) (old 10 params) (old 10 nil) (slot 10)).conj
    (((Formula.equal (slot 10 2) (old 10 I)).conj (.equal (slot 10 3) (old 10 J))).conj
      (StructuralListCodeSyntax.agree (old 10 w) (old 10 n) (slot 10 8) (old 10 wide))))

theorem raisedParameters_rename {m l} (w n z b B params nil I J wide : Fin m) (r : Fin m → Fin l) :
    (raisedParameters w n z b B params nil I J wide).rename r =
      raisedParameters (r w) (r n) (r z) (r b) (r B) (r params) (r nil) (r I) (r J) (r wide) := by
  simp only [raisedParameters, existsMany_rename, Formula.rename, ForcingWeakenedImages.data_rename,
    StructuralListCodeSyntax.agree_rename, lift_old, lift_slot]

private theorem raise_parameter_prefix {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z n width b B D nil params : Fin m} {wide : Fin 10 → Fin m}
    (shift : Derives Γ (ForcingWeakenedImages.data w width z z b B D nil wide))
    (wider : Derives Γ (.mem n width)) (tuple : Derives Γ (termList w n z b params))
    (orig : Derives Γ (StructuralListCodeSyntax.agree w n params D)) :
    Derives Γ (raisedParameters w n z b B params nil (wide 2) (wide 3) (wide 8)) := by
  have input := Derives.conjL shift
  have hw := Derives.conjL input
  have hn := Derives.conjL tuple
  refine ForcingWeakenedImages.with_tables zf shift (.conjI tuple (.conjR (.conjR (.conjR input)))) _ ?_
  intro l Δ r im zf₁ lift eqI eqJ small
  have agreed : Derives Δ (StructuralListCodeSyntax.agree (r w) (r n) (im 8) (r (wide 8))) := by
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    let s := old (m := l) 2
    let i := slot (m := l) 2 0
    let y := slot (m := l) 2 1
    let E := Formula.mem i (s (r n))
    let t := s ∘ r
    have zf₂ := HornBinderRules.zf_body 2 zf₁ E
    have step {F : Formula l} (h : Derives Δ F) := HornBinderRules.under_body 2 h E
    have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (lift h))
    have inside : Derives (Context.add E (raisedContext 2 Δ)) E := .hyp (Or.inl rfl)
    have wt := of_eq (omega_rename _ t) (send hw)
    have iw := StructuralListTraceOrder.member_member zf₂ _ _ _ wt (send hn) inside
    let out := (StructuralListFieldSyntax.field (t w) (s (im 8)) i y).iff
      (StructuralListFieldSyntax.field (t w) (t (wide 8)) i y)
    refine eliminate_objects zf₂ 1 (fun u v => (Formula.mem (v 0) (u (t w))).conj
      (StructuralListFieldSyntax.field (u (t w)) (u (t params)) (u i) (v 0)))
      (StructuralListFieldValues.exists_value zf₂ _ _ _ wt iw) out ?_
    intro d Θ u v zf₃ carry entry
    let e := u ∘ t
    have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F t u) (carry (send h))
    have keep₁ {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s u) (carry (step h))
    have inN := carry inside
    have inD := NaturalArithmeticBounds.below_mem_trans zf₃ _ _ _ _ (of_eq (omega_rename _ e) (keep hw))
      (keep (.conjL (.conjL (.conjR (.conjR input))))) (.disjR inN) (keep wider)
    have source := Derives.impE (.conjL (StructuralListCodeSyntax.agree_at _ _ _ _ _ _
      (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ e) (keep orig)) inN)) (.conjR entry)
    have left := ForcingWeakenedImages.bound_field_iff zf₃ _ _ _ _ _ _ _ _ _ _ (u y) ((u ∘ s) ∘ im)
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ (u ∘ s)) (keep₁ small)) inN (.conjR entry)
    have right := ForcingWeakenedImages.bound_field_iff zf₃ _ _ _ _ _ _ _ _ _ _ (u y) (e ∘ wide)
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (keep shift)) inD source
    simp only [Function.comp_apply, eqI, eqJ] at left right
    simp only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename]
    exact .conjI (.impI (.conjR (.impE (add (.conjR right) _) (.impE (add (.conjL left) _)
      (.conjI (add inN _) (.hyp (Or.inl rfl))))))) (.impI (.conjR (.impE (add (.conjR left) _)
        (.impE (add (.conjL right) _) (.conjI (add inD _) (.hyp (Or.inl rfl)))))))
  have maps : Derives Δ ((Formula.equal (im 2) (r (wide 2))).conj (.equal (im 3) (r (wide 3)))) := by
    rw [eqI, eqJ]
    exact .conjI (.eqRefl _) (.eqRefl _)
  unfold raisedParameters
  rw [existsMany_rename]
  apply HornBinderRules.intro_many 10 _ im
  simpa only [Formula.rename, ForcingWeakenedImages.data_rename, StructuralListCodeSyntax.agree_rename,
    lift_old, lift_slot, assign_old, assign_slot, Function.comp_apply] using
    (Derives.conjI small (.conjI maps agreed))

/-- Parameters before X, and the bound/free renaming maps used to open X and V. -/
structure ParameterOrigin (m : Nat) where
  count : Fin m
  params : Fin m
  nil : Fin m
  scope : Fin m
  productScope : Fin m
  productNil : Fin m
  productBound : Fin m
  productFree : Fin m
  validBound : Fin m
  validFree : Fin m
  wideWidth : Fin m
  validTail : Fin m

def ParameterOrigin.map {m l} (o : ParameterOrigin m) (r : Fin m → Fin l) : ParameterOrigin l :=
  ⟨r o.count, r o.params, r o.nil, r o.scope, r o.productScope, r o.productNil,
    r o.productBound, r o.productFree, r o.validBound, r o.validFree, r o.wideWidth, r o.validTail⟩

structure ValidParameters {m} (Γ : Context m) (w z B a T : Fin m) (o : ParameterOrigin m) where
  product : Fin 10 → Fin m
  valid : Fin 10 → Fin m
  first : Derives Γ (ForcingWeakenedImages.data w o.count z z o.scope o.productScope o.params o.nil product)
  second : Derives Γ (ForcingWeakenedImages.data w o.count z z o.productScope B (product 8) o.productNil valid)
  productMaps : Derives Γ ((Formula.equal (product 2) o.productBound).conj (.equal (product 3) o.productFree))
  validMaps : Derives Γ ((Formula.equal (valid 2) o.validBound).conj (.equal (valid 3) o.validFree))
  below : Derives Γ (.mem o.count o.wideWidth)
  front : Derives Γ (StructuralListCodeSyntax.agree w o.count (valid 8) o.validTail)
  fields : LawParameters Γ w o.count a (valid 8) T

def ValidParameters.map {m l} {Γ : Context m} {Δ : Context l} {w z B a T : Fin m} {o : ParameterOrigin m}
    (p : ValidParameters Γ w z B a T o) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ValidParameters Δ (r w) (r z) (r B) (r a) (r T) (o.map r) :=
  ⟨r ∘ p.product, r ∘ p.valid, of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move p.first),
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move p.second), move p.productMaps, move p.validMaps,
    move p.below, of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ r) (move p.front),
    fun s i u v y zf lift => p.fields (s ∘ r) i u v y zf (fun h => of_eq (rename_comp _ r s) (lift (move h)))⟩

/-- Eliminate the actual witnesses of the two prefix computations in the
    proof context where the V membership law is used. -/
def OpenValidParameters {m} (Γ : Context m) (w z B a T : Fin m) (o : ParameterOrigin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ out : Formula l,
    (∀ {k} {Θ : Context k} (s : Fin l → Fin k), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      ValidParameters Θ (s (r w)) (s (r z)) (s (r B)) (s (r a)) (s (r T)) (o.map (s ∘ r)) →
      Derives Θ (out.rename s)) → Derives Δ out

theorem OpenValidParameters.map {m l} {Γ : Context m} {Δ : Context l} {w z B a T : Fin m} {o : ParameterOrigin m}
    (p : OpenValidParameters Γ w z B a T o) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OpenValidParameters Δ (r w) (r z) (r B) (r a) (r T) (o.map r) := by
  intro k Θ s zf lift
  exact p (s ∘ r) zf (fun h => of_eq (rename_comp _ r s) (lift (move h)))

/-- Keep the V origin and its two later parameter renamings alongside the
    actual law table at I. -/
structure BoundParameters {m} (Γ : Context m) (w z B C K a T S YS final : Fin m) (o : ParameterOrigin m)
    (yI yJ iI iJ : Fin m) where
  before : ValidParameters Γ w z B a T o
  family : Fin 10 → Fin m
  bound : Fin 10 → Fin m
  yMaps : family 2 = yI ∧ family 3 = yJ
  iMaps : bound 2 = iI ∧ bound 3 = iJ
  atFamily : Derives Γ (ForcingWeakenedImages.data w o.count z z B C (before.valid 8) S family)
  atBound : Derives Γ (ForcingWeakenedImages.data w o.count z z C K (family 8) YS bound)
  fields : LawParameters Γ w o.count a (bound 8) final

/-- Raise the narrow table alongside the two actual V-law substitutions. -/
private theorem parameters_at_bound {m} {Γ : Context m} {w z B C K a T S : Fin m} {o : ParameterOrigin m}
    {y i : Fin 10 → Fin m} (zf : ZFContext.Evidence Γ) (start : ValidParameters Γ w z B a T o)
    (atY : Derives Γ (ForcingWeakenedImages.data w a z z B C T S y))
    (atI : Derives Γ (ForcingWeakenedImages.data w a z z C K (y 8) (y 9) i))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      BoundParameters Δ (r w) (r z) (r B) (r C) (r K) (r a) (r T) (r S) (r (y 9)) (r (i 8))
        (o.map r) (r (y 2)) (r (y 3)) (r (i 2)) (r (i 3)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have narrow : Derives Γ (termList w o.count z B (start.valid 8)) := .conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR start.second)))))
  refine ForcingWeakenedImages.with_tables zf atY (.conjI narrow (.conjR (.conjR (.conjR (.conjL atY))))) out ?_
  intro l Δ r ys zf₁ move y₂ y₃ family
  let src := start.map r move
  have yr := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move atY)
  have ir := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move atI)
  have part : Derives Δ (termList (r w) (r o.count) (r z) (r C) (ys 8)) := .conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR family)))))
  refine ForcingWeakenedImages.with_tables zf₁ ir (.conjI part (.conjR (.conjR (.conjR (.conjL ir))))) (out.rename r) ?_
  intro k Θ s is zf₂ lift i₂ i₃ atBound
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have atFamily := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift family)
  let base := start.map e keep
  have fieldsY : LawParameters Θ (e w) (e o.count) (e a) (s (ys 8)) (e (y 8)) := by
    intro d Ξ f
    exact LawParameters.raised (fun r => base.fields r) (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (keep atY))
      atFamily (congrArg s y₂) (congrArg s y₃) f
  apply of_eq (rename_comp out r s).symm
  apply use e zf₂ keep
  exact ⟨base, s ∘ ys, is, ⟨congrArg s y₂, congrArg s y₃⟩, ⟨i₂,i₃⟩, atFamily, atBound,
    fun f => LawParameters.raised (@fieldsY) (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (keep atI)) atBound i₂ i₃ f⟩

/-- The actual source table consists of one typed parent name and the same
    parameter tuple used by the V law. -/
def parentTuple {m} (w z b params names : Fin m) : Formula m :=
  existsMany 1 ((SyntaxTermSyntax.term (old 1 w) (old 1 z) (old 1 b) (slot 1 0)).conj
    (StructuralListSyntax.consCode (old 1 w) (slot 1 0) (old 1 params) (old 1 names)))

theorem parentTuple_rename {m l} (w z b params names : Fin m) (r : Fin m → Fin l) :
    (parentTuple w z b params names).rename r = parentTuple (r w) (r z) (r b) (r params) (r names) := by
  simp only [parentTuple, existsMany_rename, Formula.rename, SyntaxTermSyntax.term_rename,
    StructuralListSyntax.consCode_rename, lift_old, lift_slot]

theorem parentTuple_intro {m} {Γ : Context m} {w z b params names head : Fin m}
    (typed : Derives Γ (SyntaxTermSyntax.term w z b head))
    (cell : Derives Γ (StructuralListSyntax.consCode w head params names)) :
    Derives Γ (parentTuple w z b params names) := by
  apply HornBinderRules.intro_many 1 _ (fun _ => head)
  simpa only [Formula.rename, SyntaxTermSyntax.term_rename, StructuralListSyntax.consCode_rename,
    assign_old, assign_slot] using Derives.conjI typed cell

theorem parentTuple_raised {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B n a f params names nil free : Fin m} {narrow full : Fin 10 → Fin m}
    (inc : Derives Γ (successor a n)) (start : Derives Γ (parentTuple w z b params names))
    (part : Derives Γ (ForcingWeakenedImages.data w n z z b B params nil narrow))
    (whole : Derives Γ (ForcingWeakenedImages.data w a f z b B names free full)) :
    Derives Γ (parentTuple w z B (narrow 8) (full 8)) := by
  let out := parentTuple w z B (narrow 8) (full 8)
  refine eliminate_objects zf 1 (fun r x => (SyntaxTermSyntax.term (r w) (r z) (r b) (x 0)).conj
    (StructuralListSyntax.consCode (r w) (x 0) (r params) (r names))) start out ?_
  intro l Δ r x zf₁ move oldCell
  have fullRun := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ full r) (move whole)
  have typed := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR fullRun)))))
  refine ForcingExistOrderOpening.with_successor_table zf₁ _ _ _ _ _ _ (.conjL (.conjL fullRun))
    (of_eq (successor_rename _ _ r) (move inc)) typed (out.rename r) ?_
  intro k Θ s head tail zf₂ lift _ _ cell ht list
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have eqTail := ForcingWeakenedImages.bound_tail_agrees_with_free_arities zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e ∘ narrow) (e ∘ full)
    (of_eq (successor_rename _ _ e) (pass inc)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (lift (.conjL oldCell)))
    ht list (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (lift (.conjR oldCell))) cell
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ narrow e) (pass part))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ full e) (pass whole))
  exact of_eq (rename_comp out r s).symm (of_eq (parentTuple_rename _ _ _ _ _ e).symm
    (parentTuple_intro ht (StructuralListCodeFields.tail_subst _ _ _ _ _ (eq_symm eqTail) cell)))

/-- The source name table above the parent, with its actual predecessor arities. -/
def parentPrefix : (k : Nat) → {m : Nat} → (Fin (k + 1) → Fin m) → (w z b count params names : Fin m) → Formula m
  | 0, _, ar, w, z, b, count, params, names =>
    (successor (ar 0) count).conj (parentTuple w z b params names)
  | k+1, _, ar, w, z, b, count, params, names =>
    existsMany 2 ((successor (old 2 (ar 0)) (old 2 (ar 1))).conj
      ((SyntaxTermSyntax.term (old 2 w) (old 2 z) (old 2 b) (slot 2 0)).conj
      ((termList (old 2 w) (old 2 (ar 1)) (old 2 z) (old 2 b) (slot 2 1)).conj
      ((StructuralListSyntax.consCode (old 2 w) (slot 2 0) (slot 2 1) (old 2 names)).conj
       (parentPrefix k (fun i => old 2 (ar i.succ)) (old 2 w) (old 2 z) (old 2 b) (old 2 count) (old 2 params) (slot 2 1))))))

theorem parentPrefix_rename (k : Nat) {m l} (ar : Fin (k+1) → Fin m) (w z b count params names : Fin m) (r : Fin m → Fin l) :
    (parentPrefix k ar w z b count params names).rename r = parentPrefix k (r ∘ ar) (r w) (r z) (r b) (r count) (r params) (r names) := by
  induction k generalizing m l with
  | zero => simp only [parentPrefix, Formula.rename, successor_rename, parentTuple_rename, Function.comp_apply]
  | succ k ih =>
    simp only [parentPrefix, existsMany_rename, Formula.rename, successor_rename, SyntaxTermSyntax.term_rename,
      termList_rename, StructuralListSyntax.consCode_rename, ih, Function.comp_def, lift_old, lift_slot]

theorem parentPrefix_cons {k m} {Γ : Context m} {ar : Fin (k+2) → Fin m} {w z b count params names head tail : Fin m}
    (inc : Derives Γ (successor (ar 0) (ar 1))) (ht : Derives Γ (SyntaxTermSyntax.term w z b head))
    (tt : Derives Γ (termList w (ar 1) z b tail)) (cell : Derives Γ (StructuralListSyntax.consCode w head tail names))
    (prior : Derives Γ (parentPrefix k (fun i => ar i.succ) w z b count params tail)) :
    Derives Γ (parentPrefix (k+1) ar w z b count params names) := by
  let values : Fin 2 → Fin m := fun i => if i.val = 0 then head else tail
  have v0 : values 0 = head := rfl
  have v1 : values 1 = tail := rfl
  apply HornBinderRules.intro_many 2 _ values
  simpa only [Formula.rename, successor_rename, SyntaxTermSyntax.term_rename, termList_rename,
    StructuralListSyntax.consCode_rename, parentPrefix_rename, Function.comp_def, assign_old, assign_slot, v0, v1] using
    Derives.conjI inc (.conjI ht (.conjI tt (.conjI cell prior)))

theorem parentPrefix_tail {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {ar : Fin (k+2) → Fin m}
    {w z b count params names head tail : Fin m} (hw : Derives Γ (omega w))
    (hh : Derives Γ (.mem head w)) (ht : Derives Γ (.mem tail w))
    (cell : Derives Γ (StructuralListSyntax.consCode w head tail names))
    (p : Derives Γ (parentPrefix (k+1) ar w z b count params names)) :
    Derives Γ (parentPrefix k (fun i => ar i.succ) w z b count params tail) := by
  let out := parentPrefix k (fun i => ar i.succ) w z b count params tail
  refine eliminate_objects zf 2 (fun r v => (successor (r (ar 0)) (r (ar 1))).conj
    ((SyntaxTermSyntax.term (r w) (r z) (r b) (v 0)).conj ((termList (r w) (r (ar 1)) (r z) (r b) (v 1)).conj
    ((StructuralListSyntax.consCode (r w) (v 0) (v 1) (r names)).conj
      (parentPrefix k (fun i => r (ar i.succ)) (r w) (r z) (r b) (r count) (r params) (v 1)))))) p out ?_
  intro l Δ r v zf₁ move data_
  have wt := of_eq (omega_rename _ r) (move hw)
  have eqTail := Derives.conjR (StructuralConsUnique.injective zf₁ _ _ _ _ _ _ wt
    (SyntaxTerms.range zf₁ _ _ _ _ wt (.conjL (.conjR data_))) (.conjL (.conjL (.conjR (.conjR (.conjL (.conjR (.conjR data_)))))))
    (move hh) (move ht) (.conjL (.conjR (.conjR (.conjR data_)))) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cell)))
  let P := parentPrefix k (fun i => (r (ar i.succ)).castSucc) (r w).castSucc (r z).castSucc (r b).castSucc
    (r count).castSucc (r params).castSucc (Fin.last l)
  have atValue (t : Fin l) : P.instantiate t = parentPrefix k (fun i => r (ar i.succ)) (r w) (r z) (r b) (r count) (r params) t := by
    simp only [P, Formula.instantiate, parentPrefix_rename, Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (parentPrefix_rename k _ _ _ _ _ _ _ r).symm (of_eq (atValue (r tail))
    (.eqSubst P eqTail (of_eq (atValue (v 1)).symm (.conjR (.conjR (.conjR (.conjR data_)))))))

/-- Drop all native prefix cells and read an arbitrary internal parameter.
    The positions run from the outermost cell down to the original parameter. -/
theorem parentPrefix_parameter (k : Nat) {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {ar pos : Fin (k+1) → Fin m} {w z b count params names slot value : Fin m}
    (hw : Derives Γ (omega w)) (tuple : Derives Γ (termList w count z b params))
    (prefix_ : Derives Γ (parentPrefix k ar w z b count params names)) (inside : Derives Γ (.mem slot count))
    (lastStep : Derives Γ (successor (pos (Fin.last k)) slot))
    (steps : ∀ i : Fin k, Derives Γ (successor (pos i.castSucc) (pos i.succ))) :
    Derives Γ ((Formula.mem (pos 0) (ar 0)).conj
      ((StructuralListFieldSyntax.field w names (pos 0) value).imp (StructuralListFieldSyntax.field w params slot value))) := by
  induction k generalizing m with
  | zero =>
    let out := (Formula.mem (pos 0) (ar 0)).conj
      ((StructuralListFieldSyntax.field w names (pos 0) value).imp (StructuralListFieldSyntax.field w params slot value))
    refine eliminate_objects zf 1 (fun r v => (SyntaxTermSyntax.term (r w) (r z) (r b) (v 0)).conj
      (StructuralListSyntax.consCode (r w) (v 0) (r params) (r names))) (.conjR prefix_) out ?_
    intro l Δ r v fresh move cell
    have wt := of_eq (omega_rename _ r) (move hw)
    have nat := StructuralListTraceOrder.member_member fresh _ _ _ wt (move (.conjL tuple)) (move inside)
    have shift := of_eq (successor_rename _ _ r) (move lastStep)
    have range := SyntaxIndexLiftOrder.successor_member fresh _ _ _ _ _ wt nat (move (.conjL tuple)) (move inside) shift
      (of_eq (successor_rename _ _ r) (move (.conjL prefix_)))
    have read := StructuralListFieldCons.successor_iff fresh _ _ _ _ _ _ (r value) wt
      (SyntaxTerms.range fresh _ _ _ _ wt (.conjL cell)) (move (.conjL (.conjL (.conjR (.conjR tuple))))) nat shift (.conjR cell)
    have first : Fin.last 0 = (0 : Fin 1) := by decide
    simpa only [first, out, Formula.rename, StructuralListFieldSyntax.field_rename] using Derives.conjI range (.conjL read)
  | succ k ih =>
    let out := (Formula.mem (pos 0) (ar 0)).conj
      ((StructuralListFieldSyntax.field w names (pos 0) value).imp (StructuralListFieldSyntax.field w params slot value))
    refine eliminate_objects zf 2 (fun r v => (successor (r (ar 0)) (r (ar 1))).conj
      ((SyntaxTermSyntax.term (r w) (r z) (r b) (v 0)).conj ((termList (r w) (r (ar 1)) (r z) (r b) (v 1)).conj
      ((StructuralListSyntax.consCode (r w) (v 0) (v 1) (r names)).conj
        (parentPrefix k (fun i => r (ar i.succ)) (r w) (r z) (r b) (r count) (r params) (v 1)))))) prefix_ out ?_
    intro l Δ r v fresh move cell
    have wt := of_eq (omega_rename _ r) (move hw)
    have tail := Derives.conjL (.conjR (.conjR cell))
    have lower := ih (ar := fun i => r (ar i.succ)) (pos := fun i => r (pos i.succ)) (value := r value) fresh wt
      (of_eq (termList_rename _ _ _ _ _ r) (move tuple)) (.conjR (.conjR (.conjR (.conjR cell)))) (move inside)
      (of_eq (successor_rename _ _ r) (move lastStep)) (fun i => of_eq (successor_rename _ _ r) (move (steps i.succ)))
    have nat := StructuralListTraceOrder.member_member fresh _ _ _ wt (.conjL tail) (.conjL lower)
    have shift := of_eq (successor_rename _ _ r) (move (steps 0))
    have range := SyntaxIndexLiftOrder.successor_member fresh _ _ _ _ _ wt nat (.conjL tail) (.conjL lower) shift (.conjL cell)
    have read := StructuralListFieldCons.successor_iff fresh _ _ _ _ _ _ (r value) wt
      (SyntaxTerms.range fresh _ _ _ _ wt (.conjL (.conjR cell))) (.conjL (.conjL (.conjR (.conjR tail)))) nat shift
      (.conjL (.conjR (.conjR (.conjR cell))))
    simp only [out, Formula.rename, StructuralListFieldSyntax.field_rename]
    exact .conjI range (.impI (.impE (add (.conjR lower) _) (.impE (add (.conjL read) _) (.hyp (Or.inl rfl)))))

/-- The narrow substitution actually used for the V row's parameter tuple. -/
structure ParameterOpening {m} (Γ : Context m) (w z count b B params next : Fin m) where
  free : Fin m
  images : Fin 10 → Fin m
  run : Derives Γ (ForcingWeakenedImages.data w count z z b B params free images)
  result : images 8 = next

def ParameterOpening.map {m l} {Γ : Context m} {Δ : Context l} {w z count b B params next : Fin m}
    (p : ParameterOpening Γ w z count b B params next) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ParameterOpening Δ (r w) (r z) (r count) (r b) (r B) (r params) (r next) :=
  ⟨r p.free, r ∘ p.images, of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ p.images r) (move p.run), congrArg r p.result⟩

theorem ParameterOpening.parent {m} {Γ : Context m} {w z count b B params next ar f T S : Fin m}
    {v : Fin 10 → Fin m} (p : ParameterOpening Γ w z count b B params next) (zf : ZFContext.Evidence Γ)
    (inc : Derives Γ (successor ar count)) (old : Derives Γ (parentTuple w z b params T))
    (src : Derives Γ (ForcingWeakenedImages.data w ar f z b B T S v)) :
    Derives Γ (parentTuple w z B next (v 8)) := by
  rw [← p.result]
  exact parentTuple_raised zf inc old p.run src

set_option maxHeartbeats 1600000 in
-- Recover the lifted head and its inherited suffix from the actual
-- lifted cons list. Rebase the same operation to the old suffix.
theorem with_raised_cons_table {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z a A f b d T Prefix S head : Fin m)
    (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z)) (hA : Derives Γ (successor A a))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b T))
    (hh : Derives Γ (SyntaxTermSyntax.term w z b head))
    (hc : Derives Γ (StructuralListSyntax.consCode w head T Prefix))
    (hv : Derives Γ (ForcingWeakenedImages.data w A f z b d Prefix S v))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H : Fin l) (rows : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      rows 2 = r (v 2) → rows 3 = r (v 3) → rows 9 = r (v 9) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r d) (r head) H) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r d) H) →
      Derives Δ (StructuralListSyntax.consCode (r w) H (rows 8) (r (v 8))) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r d) (r T) (r S) rows) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL hv)
  have hZero := SyntaxIndexLiftOrder.zero_member hZ w a A z hw (.conjL hT) hA hz
  have hOld := StructuralListFieldCons.zero_value hZ w head T Prefix z hw
    (SyntaxTerms.range hZ w z b head hw hh) (.conjL (.conjL (.conjR (.conjR hT)))) hc hz
  have hP := Derives.conjL (SyntaxMixedImageCodePairs.term_lists w (v 6) (v 7) A f z d (v 8) (v 9)
    (.conjR (.conjR (.conjR (.conjR hv)))))
  refine ForcingExistOrderOpening.with_successor_table hZ w a A z d (v 8) hw hA hP out ?_
  intro l Δ r H Tail hZ1 lift hH hTail cons ht hList
  have hData := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v r) (lift hv)
  have hOld1 := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (lift hOld)
  have hField := StructuralListFieldCons.zero_value hZ1 (r w) H Tail (r (v 8)) (r z)
    (of_eq (omega_rename _ r) (lift hw)) hH hTail cons (of_eq (empty_rename _ r) (lift hz))
  have hRead := ForcingWeakenedImages.bound_field_iff hZ1 (r w) (r A) (r f) (r z) (r b) (r d)
    (r Prefix) (r S) (r z) (r head) H (r ∘ v) hData (lift hZero) hOld1
  have hRen := Derives.impE (.conjL hRead) (.conjI (lift hZero) hField)
  have suffix := ForcingWeakenedImages.rebase_bound hZ1 (r w) (r A) (r a) (r f) (r z)
    (r b) (r d) (r Prefix) (r S) (r T) (r ∘ v) hData
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hT))
  refine eliminate_objects hZ1 3 (fun s x => ForcingWeakenedImages.data (s (r w)) (s (r a)) (s (r f))
    (s (r z)) (s (r b)) (s (r d)) (s (r T)) (s (r S))
    (ForcingWeakenedImages.withBound (s ∘ r ∘ v) (x 0) (x 1) (x 2))) suffix (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hSuffix
  let e := s ∘ r
  let cols := ForcingWeakenedImages.withBound (e ∘ v) (x 0) (x 1) (x 2)
  have carry {F : Formula m} (hf : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hf))
  have cons1 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (move cons)
  have hHead1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move ht)
  have suffixEq := ForcingWeakenedImages.bound_tail_agrees hZ2 (e w) (e a) (e A) (e f) (e z) (e b) (e d)
    (e T) (e S) (e Prefix) (e S) (e head) (s H) (s Tail) cols (e ∘ v)
    (of_eq (successor_rename _ _ e) (carry hA)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hh))
    hHead1 (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move hList))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hc)) cons1 hSuffix
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v e) (carry hv))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use e (s H) cols hZ2 carry rfl rfl rfl
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (move hRen)) hHead1
    (StructuralListCodeFields.tail_subst (e w) (s H) (s Tail) (cols 8) (e (v 8)) (eq_symm suffixEq) cons1) hSuffix)

set_option maxHeartbeats 1600000 in
theorem parentPrefix_raised (k : Nat) {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {ar : Fin (k+1) → Fin m} {w z count b B params next f names free : Fin m} {images : Fin 10 → Fin m}
    (hz : Derives Γ (empty z)) (p : ParameterOpening Γ w z count b B params next)
    (before : Derives Γ (parentPrefix k ar w z b count params names))
    (run : Derives Γ (ForcingWeakenedImages.data w (ar 0) f z b B names free images)) :
    Derives Γ (parentPrefix k ar w z B count next (images 8)) := by
  induction k generalizing m with
  | zero => exact .conjI (.conjL before) (p.parent zf (.conjL before) (.conjR before) run)
  | succ k ih =>
    let out := parentPrefix (k+1) ar w z B count next (images 8)
    refine eliminate_objects zf 2 (fun r v => (successor (r (ar 0)) (r (ar 1))).conj
      ((SyntaxTermSyntax.term (r w) (r z) (r b) (v 0)).conj ((SyntaxMixedImageCodeSyntax.termList (r w) (r (ar 1)) (r z) (r b) (v 1)).conj
      ((StructuralListSyntax.consCode (r w) (v 0) (v 1) (r names)).conj
      (parentPrefix k (fun i => r (ar i.succ)) (r w) (r z) (r b) (r count) (r params) (v 1)))))) before out ?_
    intro l Δ r v zf₁ move pair
    refine with_raised_cons_table zf₁ _ _ _ _ _ _ _ _ _ _ _ (r ∘ images) (of_eq (empty_rename _ r) (move hz))
      (.conjL pair) (.conjL (.conjR (.conjR pair))) (.conjL (.conjR pair)) (.conjL (.conjR (.conjR (.conjR pair))))
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move run)) (out.rename r) ?_
    intro d Θ s H rows zf₂ lift _ _ _ _ headType cell sub
    let e := s ∘ r
    have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
    have prior := of_eq (parentPrefix_rename k _ _ _ _ _ _ _ s) (lift (.conjR (.conjR (.conjR (.conjR pair)))))
    have lower := ih (ar := fun i => e (ar i.succ)) zf₂ (of_eq (empty_rename _ e) (pass hz)) (p.map e pass) prior sub
    have list := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR sub)))))
    exact of_eq (rename_comp out r s).symm (of_eq (parentPrefix_rename (k+1) _ _ _ _ _ _ _ e).symm
      (parentPrefix_cons (of_eq (successor_rename _ _ s) (lift (.conjL pair))) headType list cell lower))

/-- The original arities and formula codes attached to this collection instance. -/
structure FamilyCodes (m : Nat) where
  count : Fin m
  validArity : Fin m
  familyArity : Fin m
  orbitArity : Fin m
  matrix : Fin m
  copy : Fin m
  validRaw : Fin m
  first : Fin m
  second : Fin m
  familyRaw : Fin m

def FamilyCodes.map {m l} (c : FamilyCodes m) (r : Fin m → Fin l) : FamilyCodes l :=
  ⟨r c.count, r c.validArity, r c.familyArity, r c.orbitArity, r c.matrix, r c.copy, r c.validRaw, r c.first, r c.second, r c.familyRaw⟩

/-- The two active schema rows, the orbit cover, and their actual common fields. -/
structure FamilyRows {m} (Γ : Context m) (w z j b G product : Fin m) (slot : Nat) (c : FamilyCodes m) where
  one : Fin m
  unit : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)
  vNames : Fin m
  vFree : Fin m
  vResult : Fin m
  yNames : Fin m
  yFree : Fin m
  yResult : Fin m
  iNames : Fin m
  iFree : Fin m
  params : Fin m
  valid : ForcingCollectionFamilyOpening.FamilyLaw Γ w z c.validArity b vNames vFree c.matrix c.copy c.validRaw vResult G pointEquation
  family : ForcingCollectionFamilyOpening.FamilyLaw Γ w z c.familyArity b yNames yFree c.first c.second c.familyRaw yResult G
  cover : OrbitCover Γ w z j b c.orbitArity iNames iFree G
  tuple : Derives Γ (termList w c.count z b params)
  parameters : LawParameters Γ w c.count c.validArity params vNames
  vZero : Derives Γ (.mem z c.validArity)
  vOne : Derives Γ (.mem one c.validArity)
  yZero : Derives Γ (.mem z c.familyArity)
  yOne : Derives Γ (.mem one c.familyArity)
  iOne : Derives Γ (.mem one c.orbitArity)
  orbitWidth : Derives Γ (SyntaxNumeralSyntax.numeral 2 c.orbitArity)
  sameV : Derives Γ (ForcingAtomicMonoImages.route 1 0 w yNames vNames)
  sameX : Derives Γ (ForcingAtomicMonoImages.route 1 slot w vNames product)
  sameY : Derives Γ (ForcingAtomicMonoImages.route 0 1 w yNames iNames)

/-- Prefix only the product table. The valid law, family law and cover keep
    their actual tables and guards. -/
def FamilyRows.prefixed_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product extended head pos : Fin m} {slot : Nat} {c : FamilyCodes m}
    (h : FamilyRows Γ w z j b G product slot c)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem head w)) (ht : Derives Γ (.mem product w))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot pos))
    (cell : Derives Γ (StructuralListSyntax.consCode w head product extended)) :
    FamilyRows Γ w z j b G extended (slot+1) c :=
  ⟨h.one, h.unit, h.vNames, h.vFree, h.vResult, h.yNames, h.yFree, h.yResult, h.iNames, h.iFree, h.params,
    h.valid, h.family, h.cover, h.tuple, h.parameters, h.vZero, h.vOne, h.yZero, h.yOne, h.iOne, h.orbitWidth,
    h.sameV, target_route_after_cons zf hw hh ht num cell h.sameX, h.sameY⟩

def FamilyRows.map {m l} {Γ : Context m} {Δ : Context l} {w z j b G product : Fin m} {slot} {c : FamilyCodes m}
    (h : FamilyRows Γ w z j b G product slot c) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    FamilyRows Δ (r w) (r z) (r j) (r b) (r G) (r product) slot (c.map r) :=
  ⟨r h.one, of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.unit),
    r h.vNames, r h.vFree, r h.vResult, r h.yNames, r h.yFree, r h.yResult, r h.iNames, r h.iFree, r h.params,
    h.valid.map r move, h.family.map r move, h.cover.map r move, of_eq (termList_rename _ _ _ _ _ r) (move h.tuple),
    fun s i u v y zf step => h.parameters (s ∘ r) i u v y zf (fun pr => of_eq (rename_comp _ r s) (step (move pr))),
    move h.vZero, move h.vOne, move h.yZero, move h.yOne, move h.iOne, of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.orbitWidth),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move h.sameV),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move h.sameX),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move h.sameY)⟩

open ForcingCollectionFamilyOpening (FamilyIndex) in
def mapFamilyIndex {m l} {Γ : Context m} {Δ : Context l}
    {w z b a T S first second G index : Fin m} {kind : Fin 4} {point : YesMetaZFC.Automation.ObjectHorn.Expr 3}
    (f : FamilyIndex Γ w z b a T S first second G index kind point)
    (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    FamilyIndex Δ (r w) (r z) (r b) (r a) (r T) (r S) (r first) (r second) (r G) (r index) kind point := by
  refine ⟨r f.next, r f.table, r f.raw, r f.Q, ?_, ?_, move f.indexNat, move f.baseNat, ?_, ?_, ?_, ?_⟩
  · exact of_eq (successor_rename _ _ r) (move f.succ_)
  · exact of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move f.cons)
  · exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move f.headAt)
  · exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move f.query)
  · let read := f.parts.map r move
    refine ⟨read.leftRaw, read.rightRaw, read.left, read.right, ?_, ?_, read.head, read.queries⟩
    · rw [← ForcingSchemaSeparation.parentInputs_map first second r]
      exact read.leftExpr
    · rw [← ForcingSchemaSeparation.parentInputs_map first second r]
      exact read.rightExpr
  · exact of_eq (implication_rename _ _ _ _ _ _ r) (move f.positive)

open ForcingCollectionFamilyOpening ForcingCollectionPoint in
/-- Discharge the initial callback of the V equation and pass its actual Y witness to the return branch. -/
def open_family_from_initial {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count second sc}
    (zf : ZFContext.Evidence Δ) (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    {av Tv nil a T Sf G index term child condition one two V Bot matrix copy yf ys rawY b : Fin l}
    (openY : AtValidWitness Δ (r w) (r z) matrix copy yf ys (r row.count) rawY (r ∘ row.gs) (row.leafEvidence.map r))
    (y : FamilyIndex Δ (r w) (r z) b a T Sf yf ys G index)
    (v : FamilyIndex Δ (r w) (r z) b av Tv nil matrix copy G index 3 pointEquation)
    (reading : Reading Δ 0 (rightOf pointEquation) (ForcingSchemaSeparation.ParentInputs matrix copy)
      (r w) (r z) b v.next v.table nil v.parts.rightRaw v.parts.right)
    (unit : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (n2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (bottom : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) Bot))
    (yInputs : Derives Δ (HornExprSyntax.environmentNat 3 (r w) (ForcingSchemaSeparation.ParentInputs yf ys)))
    (vInputs : Derives Δ (HornExprSyntax.environmentNat 3 (r w) (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (atY : Derives Δ (StructuralListFieldSyntax.field (r w) y.table two V))
    (atV : Derives Δ (StructuralListFieldSyntax.field (r w) v.table one V))
    (inProduct : Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G reading.left))
    (validSize : Derives Δ (successor (r (row.gs 3)) v.next)) (familySize : Derives Δ (successor (r (row.gs 3)) y.next))
    (witnessTerm : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b term))
    (childTerm : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b child))
    (conditionTerm : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b condition))
    (typed : Derives Δ (formulaCode (r w) G (r z) b))
    {sourceAr K A S Q old parent k args params compactChild srcParent srcChild parentName three six : Fin l}
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b args)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (wide : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (atJ : Derives Δ (.mem (r j) (r f)))
    (countNat : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (validNat : Derives Δ (.mem av (r w))) (interval : BackgroundInterval Δ (r w) (r (sc 1)) av Tv bg.base)
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent bg.base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (length : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    (compact : ForcingCollectionFields.Pair Δ (r w) child term params compactChild K)
    (original : ForcingCollectionFields.Pair Δ (r w) child term srcParent srcChild A)
    (parentCell : Derives Δ (StructuralListSyntax.consCode (r w) parentName params srcParent)) (pn : Derives Δ (.mem parentName (r w)))
    (parameters : LawParameters Δ (r w) (r count) av params Tv)
    (sourceWidth : Derives Δ (successor sourceAr (r (sc 1))))
    (query : Derives Δ (substituted (r w) A S sourceAr (r f) (r z) b (r first) Q))
    (positive : Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G Q))
    (guardSeed : InitialSeedGuard Δ (r w) (r z) b (r j) args G term one condition child index)
    (forty : Derives Δ (SyntaxNumeralSyntax.numeral 40 k)) (n3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three))
    (n6 : Derives Δ (SyntaxNumeralSyntax.numeral 6 six)) (emptyTable : Derives Δ (termList (r w) (r z) (r z) b nil)) :=
  openY id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) y v reading unit n2 bottom yInputs vInputs atY atV inProduct
    validSize familySize witnessTerm childTerm conditionTerm typed (by
      intro n Θ s D childTable table left right zf₁ step firstCell g site col childCell condCell seed
      let e := s ∘ r
      have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
      have num {i : Nat} {v : Fin l} (pr : Derives Δ (SyntaxNumeralSyntax.numeral i v)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step pr)
      have nat {v : Fin l} (pr : Derives Δ (SyntaxTermSyntax.term (r w) (r z) b v)) := step (SyntaxTerms.range zf _ _ _ _ hw pr)
      have same := OmegaUniversal.successor_unique sourceAr (r (sc 2)) (r (sc 1)) (ZFContext.arithmetic zf).base.extensionality sourceWidth (.conjL (.conjR (.conjR chain)))
      let P := substituted (r w).castSucc A.castSucc S.castSucc (Fin.last l) (r f).castSucc (r z).castSucc b.castSucc (r first).castSucc Q.castSucc
      have atWidth (x : Fin l) : P.instantiate x = substituted (r w) A S x (r f) (r z) b (r first) Q := by
        simp only [P, Formula.instantiate, substituted_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
      have source := of_eq (atWidth (r (sc 2))) (.eqSubst P same (of_eq (atWidth sourceAr).symm query))
      refine prove_initial_seed (r := e) seed zf₁ pass compare (mapFamilyIndex v s step) col site
        (of_eq (successor_rename _ _ s) (step validSize)) firstCell childCell condCell (s K) (s A) (s S) (s Q) (s G) (s old) (s parent)
        (bg.map s step) (of_eq (omega_rename _ s) (step hw)) (of_eq (empty_rename _ s) (step hz)) (num wide) (step atJ) (step countNat)
        (of_eq (SchemaIndexSyntax.chain_rename _ _ s) (step chain)) (step validNat) (nat witnessTerm) (nat childTerm) (nat conditionTerm) ?_
        (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (step ground))
        (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (step runtime))
        (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ s) (step length)) (compact.map s step) (original.map s step)
        (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (step parentCell)) (step pn)
        (of_eq (successor_rename _ _ s) (step (ForcingCompilerQuotation.numeral_successor zf 0 _ _ hz unit))) ?_
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step source)) (of_eq (implication_rename _ _ _ _ _ _ s) (step positive)) ?_
        (num forty) (num n2) (num n3) (num n6) (of_eq (termList_rename _ _ _ _ _ s) (step emptyTable))
      · intro k Ξ t i x y zf₂ up
        exact interval (t ∘ s) i x y zf₂ (fun h => of_eq (rename_comp _ s t) (up (step h)))
      · intro k Ξ t i u v y zf₂ up
        exact parameters (t ∘ s) i u v y zf₂ (fun h => of_eq (rename_comp _ s t) (up (step h)))
      · intro k Ξ t zf₂ up
        exact guardSeed (t ∘ s) zf₂ (fun h => of_eq (rename_comp _ s t) (up (step h)))) bottom

open ForcingCollectionFamilyOpening (FamilyIndex) in
/-- Read the valid equation and family implication at the same actual index.
    Their prefixed tables read the same V at slots 1 and 2 respectively. -/
theorem FamilyRows.with_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product idx two : Fin m} {slot : Nat} {c : FamilyCodes m}
    (rows : FamilyRows Γ w z j b G product slot c)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (ht : Derives Γ (SyntaxTermSyntax.term w z b idx))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ (v : FamilyIndex Δ (r w) (r z) (r b) (r c.validArity) (r rows.vNames) (r rows.vFree)
          (r c.matrix) (r c.copy) (r G) (r idx) 3 pointEquation)
        (f : FamilyIndex Δ (r w) (r z) (r b) (r c.familyArity) (r rows.yNames) (r rows.yFree)
          (r c.first) (r c.second) (r G) (r idx)),
      ForcingCollectionPoint.Reading Δ 0 (ForcingCollectionPoint.rightOf pointEquation)
        (ForcingSchemaSeparation.ParentInputs (r c.matrix) (r c.copy))
        (r w) (r z) (r b) v.next v.table (r rows.vFree) v.parts.rightRaw v.parts.right →
      ∀ V, Derives Δ (StructuralListFieldSyntax.field (r w) v.table (r rows.one) V) →
      Derives Δ (StructuralListFieldSyntax.field (r w) f.table (r two) V) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine rows.valid.read_index (kind := 3) zf rfl hw hz hG ht out ?_
  intro l Δ r zf₁ move v
  let raised := rows.map r move
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  refine v.with_valid_operands zf₁ hw₁ raised.valid.inputs (out.rename r) ?_
  intro n Θ s zf₂ up pair
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) :=
    of_eq (rename_comp F r s) (up (move h))
  let atBoth := rows.map e pass
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r s).symm
  refine atBoth.family.at_index zf₂ hw₂ (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass ht)) (out.rename e) ?_
  intro k Ξ t zf₃ lift f
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) :=
    of_eq (rename_comp F e t) (lift (pass h))
  have hw₃ := of_eq (omega_rename _ u) (keep hw)
  have h1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep rows.unit)
  apply of_eq (rename_comp out e t).symm
  refine eliminate_objects zf₃ 1 (fun a x =>
    (Formula.mem (x 0) (a (u w))).conj
      (StructuralListFieldSyntax.field (a (u w)) (a (u rows.yNames)) (a (u rows.one)) (x 0)))
    (StructuralListFieldValues.exists_value zf₃ _ _ _ hw₃ (SyntaxNumerals.range zf₃ 1 _ _ hw₃ h1))
    (out.rename u) ?_
  intro d Ω a x zf₄ step found
  let g := a ∘ u
  let q := a ∘ t
  let p := q ∘ s
  have carry {F : Formula m} (h : Derives Γ F) :=
    of_eq (rename_comp F u a) (step (keep h))
  have fromPair {F : Formula n} (h : Derives Θ F) :=
    of_eq (rename_comp F t a) (step (lift h))
  have fromValid {F : Formula l} (h : Derives Δ F) :=
    of_eq (rename_comp F s q) (fromPair (up h))
  let v₁ := mapFamilyIndex v p fromValid
  let f₁ := mapFamilyIndex f a step
  have pair₁ := pair.map q fromPair
  change ForcingCollectionPoint.Reading Ω 0 _ (p ∘ ForcingSchemaSeparation.ParentInputs (r c.matrix) (r c.copy))
    _ _ _ _ _ _ _ _ at pair₁
  rw [ForcingSchemaSeparation.parentInputs_map] at pair₁
  have hw₄ := of_eq (omega_rename _ g) (carry hw)
  have hz₄ := of_eq (empty_rename _ g) (carry hz)
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (carry rows.unit)
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (carry h2)
  have vOld := ForcingAtomicMonoImages.use_route 1 0 _ _ _ _ _ _
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (carry rows.sameV)) one hz₄ (.conjR found)
  have atV := StructuralListFieldCons.successor_backward zf₄ _ _ _ _ _ _ _ hw₄ v₁.indexNat v₁.baseNat
    (SyntaxNumerals.range zf₄ 0 _ _ hw₄ hz₄) (ForcingCompilerQuotation.numeral_successor zf₄ 0 _ _ hz₄ one)
    v₁.cons vOld
  have atF := StructuralListFieldCons.successor_backward zf₄ _ _ _ _ _ _ _ hw₄ f₁.indexNat f₁.baseNat
    (SyntaxNumerals.range zf₄ 1 _ _ hw₄ one) (ForcingCompilerQuotation.numeral_successor zf₄ 1 _ _ one two)
    f₁.cons (.conjR found)
  exact of_eq (rename_comp out u a).symm
    (use g zf₄ carry v₁ f₁ pair₁ (x 0) atV atF)

set_option maxHeartbeats 240000 in
/-- Lift both schema laws and their cover on the actual product maps. The
    local guard may strengthen the weakened guard of the three queries. -/
theorem FamilyRows.with_orbit_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : FamilyCodes m} {im : Fin 10 → Fin m}
    (rows : FamilyRows Γ w z j b G product slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : Fin 10 → Fin l, v 2 = r (im 2) → v 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.validArity) (r z) (r z) (r b) (r B) (r rows.vNames) (r rows.vFree) v) →
      ∀ y : Fin 10 → Fin l, y 2 = r (im 2) → y 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.familyArity) (r z) (r z) (r b) (r B) (r rows.yNames) (r rows.yFree) y) →
      ∀ i : Fin 10 → Fin l, i 2 = r (im 2) → i 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.orbitArity) (r j) (r z) (r b) (r B) (r rows.iNames) (r rows.iFree) i) →
      ∀ p : Fin 10 → Fin l, Derives Δ (ForcingWeakenedImages.data (r w) (r c.count) (r z) (r z) (r b) (r B) (r rows.params) (r rows.vFree) p) → p 2 = v 2 → p 3 = v 3 →
      ∀ active : FamilyRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) slot (c.map r), active.vNames = v 8 → active.yNames = y 8 → active.iNames = i 8 → active.iFree = i 9 → active.params = p 8 → Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf rows.valid.query rows.valid.proof opening weak hz out ?_
  intro l Δ r v Qv zf₁ move vb vf vRun vSub vRoot
  let first := rows.map r move
  have op₁ := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im r) (move opening)
  have w₁ := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak)
  have z₁ := of_eq (empty_rename _ r) (move hz)
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf₁ first.family.query first.family.proof op₁ w₁ z₁ (out.rename r) ?_
  intro k Θ s y Qy zf₂ step yb yf yRun ySub yRoot
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  let second := rows.map e pass
  have op₂ := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im e) (pass opening)
  have w₂ := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (pass weak)
  have z₂ := of_eq (empty_rename _ e) (pass hz)
  apply of_eq (rename_comp out r s).symm
  refine ForcingCollectionFamilyOpening.with_raised_positive_on_maps zf₂ second.cover.query second.cover.positive op₂ w₂ z₂ (out.rename e) ?_
  intro d Ξ t i Qi zf₃ third ib iff_ iRun iSub iRoot
  let f := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (third (pass pr))
  have fromV {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (third (step pr))
  have vv := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v (t ∘ s)) (fromV vRun)
  let old := rows.map f keep
  apply of_eq (rename_comp out e t).symm
  refine ForcingWeakenedImages.with_tables zf₃ vv (.conjI old.tuple (.conjR (.conjR (.conjR (.conjL vv))))) (out.rename f) ?_
  intro n Ω h p zf₄ lift pb pf pRun
  let g := h ∘ f
  let Y := h ∘ t
  let V := Y ∘ s
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F f h) (lift (keep pr))
  have fromLeft {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F (t ∘ s) h) (lift (fromV pr))
  have fromRight {F : Formula k} (pr : Derives Θ F) := of_eq (rename_comp F t h) (lift (third pr))
  let base := rows.map g send
  have left := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v V) (fromLeft vRun)
  have right := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ y Y) (fromRight yRun)
  have orbit := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ i h) (lift iRun)
  have prod := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im g) (send opening)
  have om := Derives.conjL (.conjL prod)
  have zero := of_eq (empty_rename _ g) (send hz)
  have routeV := bound_route_after_opening (src := 1) (dst := 0) zf₄ right left
    ((congrArg V vb).trans (congrArg Y yb).symm) ((congrArg V vf).trans (congrArg Y yf).symm)
    base.unit zero base.yOne base.vZero base.sameV
  have routeX := bound_route_after_opening (src := 1) (dst := slot) zf₄ left prod
    (congrArg V vb).symm (congrArg V vf).symm base.unit (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (send num))
    base.vOne (send inside) base.sameX
  have routeY := bound_route_after_opening (src := 0) (dst := 1) zf₄ right orbit
    ((congrArg h ib).trans (congrArg Y yb).symm) ((congrArg h iff_).trans (congrArg Y yf).symm)
    zero base.unit base.yZero base.iOne base.sameY
  have narrow := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR pRun)))))
  have vQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ V) (fromLeft vSub)
  have yQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ Y) (fromRight ySub)
  have iQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ h) (lift iSub)
  have qualify {q : Fin n} (typ : Derives Ω (formulaCode (g w) q (g z) (g B)))
      (pos : Derives Ω (implication (OriginalAxiomCodeTest.test false) (g w) (g z) (g B) (g W) q)) :=
    ForcingRelationGuardProof.chain zf₄ (OriginalAxiomCodeTest.test false) _ _ _ _ _ _ om zero
      (of_eq (formulaCode_rename _ _ _ _ g) (send typed)) (of_eq (formulaCode_rename _ _ _ _ g) (send (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak)))
      typ (of_eq (implication_rename _ _ _ _ _ _ g) (send support)) pos
  apply of_eq (rename_comp out f h).symm
  let active : FamilyRows Ω (g w) (g z) (g j) (g B) (g H) (g (im 8)) slot (c.map g) :=
    ⟨base.one, base.unit, V (v 8), V (v 9), V Qv, Y (y 8), Y (y 9), Y Qy, h (i 8), h (i 9), p 8,
    ⟨base.valid.inputs, base.valid.body, vQ, qualify (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ vQ)
      (of_eq (implication_rename _ _ _ _ _ _ V) (fromLeft vRoot))⟩,
    ⟨base.family.inputs, base.family.body, yQ, qualify (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ yQ)
      (of_eq (implication_rename _ _ _ _ _ _ Y) (fromRight yRoot))⟩,
    ⟨base.cover.raw, h Qi, base.cover.quote, iQ, qualify (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ iQ)
      (of_eq (implication_rename _ _ _ _ _ _ h) (lift iRoot))⟩, narrow,
    (fun r' => LawParameters.raised (fun m => base.parameters m) left pRun pb pf r'), base.vZero, base.vOne, base.yZero, base.yOne, base.iOne, base.orbitWidth,
    routeV, routeX, routeY⟩
  exact use g zf₄ send (V ∘ v) (congrArg V vb) (congrArg V vf) left (Y ∘ y) (congrArg Y yb) (congrArg Y yf) right (h ∘ i) (congrArg h ib) (congrArg h iff_) orbit p pRun pb pf active rfl rfl rfl rfl rfl

theorem FamilyRows.with_opening_on_valid {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : FamilyCodes m} {im : Fin 10 → Fin m}
    (rows : FamilyRows Γ w z j b G product slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : Fin 10 → Fin l, v 2 = r (im 2) → v 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.validArity) (r z) (r z) (r b) (r B) (r rows.vNames) (r rows.vFree) v) →
      ∀ y : Fin 10 → Fin l, y 2 = r (im 2) → y 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.familyArity) (r z) (r z) (r b) (r B) (r rows.yNames) (r rows.yFree) y) →
      ∀ i : Fin 10 → Fin l, i 2 = r (im 2) → i 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r c.orbitArity) (r j) (r z) (r b) (r B) (r rows.iNames) (r rows.iFree) i) →
      ∀ p : Fin 10 → Fin l, Derives Δ (ForcingWeakenedImages.data (r w) (r c.count) (r z) (r z) (r b) (r B) (r rows.params) (r rows.vFree) p) →
      ∀ active : FamilyRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) slot (c.map r), active.vNames = v 8 → active.yNames = y 8 → active.iFree = i 9 → active.params = p 8 → Derives Δ (out.rename r)) : Derives Γ out :=
  rows.with_orbit_table zf opening weak hz typed support num inside out
    (fun r fresh move v vb vf vr y yb yf yr i ib iff_ ir p pr _ _ active vNames yNames _ iFree params =>
      use r fresh move v vb vf vr y yb yf yr i ib iff_ ir p pr active vNames yNames iFree params)

theorem FamilyRows.with_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : FamilyCodes m} {im : Fin 10 → Fin m}
    (rows : FamilyRows Γ w z j b G product slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FamilyRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) slot (c.map r) → Derives Δ (out.rename r)) : Derives Γ out := by
  exact rows.with_opening_on_valid zf opening weak hz typed support num inside out
    (fun r zf₁ move _ _ _ _ _ _ _ _ _ _ _ _ _ _ active _ _ _ _ => use r zf₁ move active)

structure SeedCodes (m : Nat) extends FamilyCodes m where
  freeArity : Fin m
  carrierSlot : Fin m
  validOffset : Fin m
  parameterNext : Fin m
  sourceMatrix : Fin m
  secondSource : Fin m

def SeedCodes.map {m l} (c : SeedCodes m) (r : Fin m → Fin l) : SeedCodes l :=
  ⟨c.toFamilyCodes.map r, r c.freeArity, r c.carrierSlot, r c.validOffset, r c.parameterNext, r c.sourceMatrix, r c.secondSource⟩

/-- The source sentence code and its forcing output at the actual second-matrix site. -/
structure SecondMatrixRow {m} (Γ : Context m) (w z f j ar raw output : Fin m) : Prop where
  typed : Derives Γ (formulaCode w raw ar z)
  compiled : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain w z f j ar raw output)

def SecondMatrixRow.map {m l} {Γ : Context m} {Δ : Context l} {w z f j ar raw output : Fin m}
    (row : SecondMatrixRow Γ w z f j ar raw output) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    SecondMatrixRow Δ (r w) (r z) (r f) (r j) (r ar) (r raw) (r output) :=
  ⟨of_eq (formulaCode_rename _ _ _ _ r) (move row.typed),
   of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move row.compiled)⟩

/-- The V and Y laws at this node come from the same ground row as the comparison of the two source matrices. -/
inductive SeedOrigin {m} (Γ : Context m) :
    (w z f j count pinned offset matrix copy first second va ya raw : Fin m) → Type where
  | fromRow {n} {Θ : Context n} {w z f j count pinned other : Fin n} {sc : Fin 4 → Fin n}
      (row : ForcingCollectionSeeds.GroundRow Θ ForcingTargetTheory.constructibleNameDomain w z f j count other sc)
      (compare : ForcingCollectionAssignment.SiteComparisons Θ w z f count pinned other sc)
      (sourceChain : Derives Θ (SchemaIndexSyntax.chain count sc))
      {rawSecond : Fin n} (secondRow : SecondMatrixRow Θ w z f j (sc 3) rawSecond other)
      (r : Fin n → Fin m) (move : ∀ {P}, Derives Θ P → Derives Γ (P.rename r))
      {matrix copy first second va ya : Fin m}
      (validWidth : Derives Γ (.equal va (r (row.gs 1)))) (familyWidth : Derives Γ (.equal ya (r (row.gs 1))))
      (witness : ForcingCollectionFamilyOpening.AtValidWitness Γ (r w) (r z) matrix copy first second
        (r row.count) (r row.schemas.witness) (r ∘ row.gs) (row.leafEvidence.map r)) :
      SeedOrigin Γ (r w) (r z) (r f) (r j) (r count) (r pinned) (r (sc 1)) matrix copy first second va ya (r rawSecond)

def SeedOrigin.map {m l} {Γ : Context m} {Δ : Context l} {w z f j count pinned offset matrix copy first second va ya raw : Fin m}
    (src : SeedOrigin Γ w z f j count pinned offset matrix copy first second va ya raw)
    (s : Fin m → Fin l) (up : ∀ {P}, Derives Γ P → Derives Δ (P.rename s)) :
    SeedOrigin Δ (s w) (s z) (s f) (s j) (s count) (s pinned) (s offset)
      (s matrix) (s copy) (s first) (s second) (s va) (s ya) (s raw) := by
  cases src with
  | fromRow row compare sourceChain secondRow r move vw yw witness =>
    refine .fromRow row compare sourceChain secondRow (s ∘ r) (fun pr => of_eq (rename_comp _ r s) (up (move pr))) (up vw) (up yw) ?_
    exact witness.map s up

open ForcingCollectionFamilyOpening in
def SeedOrigin.returnAt {m} {Γ : Context m} {w z f j count pinned offset matrix copy first second va ya raw : Fin m}
    (src : SeedOrigin Γ w z f j count pinned offset matrix copy first second va ya raw) {b T S G idx : Fin m}
    (y : FamilyIndex Γ w z b ya T S first second G idx) (two Bot : Fin m)
    (close : Fin m → Fin m → ∀ {i}, Context i → (Fin m → Fin i) → Fin i → Fin i → Fin i → Fin i → Fin i →
      (∀ {d}, (Fin i → Fin d) → Fin d → Fin d → Formula d) → Prop → Prop :=
      fun _ _ {_} _ _ _ _ _ _ _ _ target => target) : Prop := by
  cases src with
  | @fromRow _ _ _ _ _ _ _ _ other sc row _ _ _ _ r _ _ _ _ _ _ _ _ _ _ =>
    exact AtFamilyReturn Γ id _ _ (r row.count) (r row.schemas.witness) _ _ (r ∘ row.gs)
      (row.leafEvidence.map r) y two Bot Bot (close (r (sc 3)) (r other))

open ForcingCollectionFamilyOpening ForcingCollectionPoint in
theorem SeedOrigin.at_fixed_index {m} {Γ : Context m} {w z f j count pinned offset matrix copy first second va ya raw : Fin m}
    (src : SeedOrigin Γ w z f j count pinned offset matrix copy first second va ya raw)
    {b T S Tv nil G idx term child cond one two V Bot K A free Q old par k args params small srcParent srcChild parentName ar sourceF three six : Fin m}
    (zf : ZFContext.Evidence Γ) (y : FamilyIndex Γ w z b ya T S first second G idx)
    (v : FamilyIndex Γ w z b va Tv nil matrix copy G idx 3 pointEquation)
    (reading : Reading Γ 0 (rightOf pointEquation) (ForcingSchemaSeparation.ParentInputs matrix copy)
      w z b v.next v.table nil v.parts.rightRaw v.parts.right)
    (unit : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (n2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (yInputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (vInputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (atY : Derives Γ (StructuralListFieldSyntax.field w y.table two V))
    (atV : Derives Γ (StructuralListFieldSyntax.field w v.table one V))
    (inProduct : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G reading.left))
    (witnessTerm : Derives Γ (SyntaxTermSyntax.term w z b term)) (childTerm : Derives Γ (SyntaxTermSyntax.term w z b child))
    (conditionTerm : Derives Γ (SyntaxTermSyntax.term w z b cond)) (typed : Derives Γ (formulaCode w G z b))
    (bg : OrbitBackground Γ w z f j k b args) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (wide : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (atJ : Derives Γ (.mem j f)) (countNat : Derives Γ (.mem count w))
    (validNat : Derives Γ (.mem va w)) (interval : BackgroundInterval Γ w offset va Tv bg.base)
    (ground : Derives Γ (ForcingReflexiveImages.replacement w f z b old j par bg.base))
    (runtime : Derives Γ (ForcingReflexiveImages.replacement w f z b old j cond free))
    (length : Derives Γ (StructuralListLengthSyntax.hasLength w K offset))
    (compact : ForcingCollectionFields.Pair Γ w child term params small K)
    (original : ForcingCollectionFields.Pair Γ w child term srcParent srcChild A)
    (cell : Derives Γ (StructuralListSyntax.consCode w parentName params srcParent)) (pn : Derives Γ (.mem parentName w))
    (parameters : LawParameters Γ w count va params Tv) (sourceWidth : Derives Γ (successor ar offset))
    (sourceFCode : Derives Γ (SyntaxNumeralSyntax.numeral 42 sourceF))
    (query : Derives Γ (substituted w A free ar sourceF z b pinned Q))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (guardSeed : InitialSeedGuard Γ w z b j args G term one cond child idx)
    (forty : Derives Γ (SyntaxNumeralSyntax.numeral 40 k)) (n3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (n6 : Derives Γ (SyntaxNumeralSyntax.numeral 6 six)) (emptyTable : Derives Γ (termList w z z b nil))
    (returned : src.returnAt y two Bot) : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let F := substituted w.castSucc A.castSucc free.castSucc ar.castSucc (Fin.last m) z.castSucc b.castSucc pinned.castSucc Q.castSucc
  have atF (x : Fin m) : F.instantiate x = substituted w A free ar x z b pinned Q := by
    simp only [F, Formula.instantiate, substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have onSource := of_eq (atF f) (.eqSubst F (SyntaxNumerals.unique zf 42 _ _ sourceFCode wide) (of_eq (atF sourceF).symm query))
  cases src with
  | fromRow row compare sourceChain secondRow r move vw yw witness =>
    have chain := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain)
    have next {a x : Fin m} (base : Derives Γ (.equal a (r (row.gs 1)))) (succ_ : Derives Γ (successor x a)) :=
      InstantiateBinderGeometry.successor_point zf _ _ _ _ base (.conjL (.conjR (.conjR chain))) succ_
    have atLast {x : Fin m} (h : Derives Γ (.equal x (r (row.gs 2)))) :=
      GodelUnpairArithmetic.successor_base_subst _ _ _ (eq_symm h) (.conjR (.conjR (.conjR chain)))
    exact open_family_from_initial (row := row) zf move (fun ρ => compare.firstSecond ρ) witness y v reading unit n2 bottom
      yInputs vInputs atY atV inProduct (atLast (next vw v.succ_)) (atLast (next yw y.succ_))
      witnessTerm childTerm conditionTerm typed bg hw hz wide atJ countNat (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move sourceChain))
      validNat interval ground runtime length compact original cell pn parameters sourceWidth onSource positive guardSeed
      forty n3 n6 emptyTable returned

/-- The two active laws with the actual background of the initial seed. -/
structure SeedRows {m} (Γ : Context m) (w z j b G product args : Fin m) (slot : Nat) (c : SeedCodes m)
    extends FamilyRows Γ w z j b G product slot c.toFamilyCodes where
  orbitFields : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w args iFree)
  origin : SeedOrigin Γ w z c.freeArity j c.count c.sourceMatrix c.validOffset c.matrix c.copy c.first c.second c.validArity c.familyArity c.secondSource
  freeCode : Derives Γ (SyntaxNumeralSyntax.numeral 42 c.freeArity)
  selectedCode : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)
  carrierCode : Derives Γ (SyntaxNumeralSyntax.numeral 40 c.carrierSlot)
  firstStep : Derives Γ (successor c.parameterNext c.count)
  secondStep : Derives Γ (successor c.validOffset c.parameterNext)
  background : LawBackground Γ w z c.freeArity j c.carrierSlot b args c.validOffset c.validArity vNames
  familyBackground : LawBackground Γ w z c.freeArity j c.carrierSlot b args c.validOffset c.familyArity yNames
  familyParameters : LawParameters Γ w c.count c.familyArity params yNames

def SeedRows.map {m l} {Γ : Context m} {Δ : Context l} {w z j b G product args : Fin m} {slot} {c : SeedCodes m}
    (rows : SeedRows Γ w z j b G product args slot c) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    SeedRows Δ (r w) (r z) (r j) (r b) (r G) (r product) (r args) slot (c.map r) :=
  ⟨rows.toFamilyRows.map r move, (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (rows.orbitFields i))), rows.origin.map r move, of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.freeCode),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.selectedCode), of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.carrierCode),
    of_eq (successor_rename _ _ r) (move rows.firstStep), of_eq (successor_rename _ _ r) (move rows.secondStep), rows.background.map r move, rows.familyBackground.map r move,
    fun s i u v y zf step => rows.familyParameters (s ∘ r) i u v y zf (fun pr => of_eq (rename_comp _ r s) (step (move pr)))⟩

/-- Read Y and I from the very tables on which the family law and the orbit
    cover run.  Their common background is preserved through both readings. -/
theorem SeedRows.with_family_background {m} {Γ : Context m} {w z j b G product args : Fin m}
    {slot : Nat} {c : SeedCodes m} (rows : SeedRows Γ w z j b G product args slot c)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ bg : OrbitBackground Δ (r w) (r z) (r c.freeArity) (r j) (r c.carrierSlot) (r b) (r args),
      BackgroundInterval Δ (r w) (r c.validOffset) (r c.familyArity) (r rows.yNames) bg.base →
      ∀ orbit : OrbitBackground Δ (r w) (r z) (r c.freeArity) (r j) (r c.carrierSlot) (r b) (r rows.iFree),
      orbit.base = bg.base → ∀ Y I : Fin l,
      Derives Δ ((StructuralListFieldSyntax.field (r w) (r rows.yNames) (r z) Y).conj
        (StructuralListFieldSyntax.field (r w) (r rows.iNames) (r rows.one) Y)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r rows.iNames) (r z) I) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have zero := SyntaxNumerals.range zf 0 _ _ hw hz
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r rows.yNames) (r z) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw zero) out ?_
  intro l Δ r y zf₁ move familyHead
  have wt := of_eq (omega_rename _ r) (move hw)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r rows.iNames)) (s (r z)) (v 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ wt (move zero)) (out.rename r) ?_
  intro n Θ s i zf₂ step boundHead
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine rows.familyBackground.run e zf₂ pass (out.rename e) ?_
  intro k Ξ t zf₃ lift bg interval
  let a := t ∘ e
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass pr))
  have rise {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (step pr))
  let current := rows.map a send
  have Y := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (t ∘ s)) (rise (.conjR familyHead))
  have YatI := ForcingAtomicMonoImages.use_route 0 1 _ _ _ _ _ _ current.sameY
    (of_eq (empty_rename _ a) (send hz)) current.unit Y
  let orbit := bg.on_orbit_table zf₃ (of_eq (omega_rename _ a) (send hw)) current.orbitFields
  exact of_eq (rename_comp out e t).symm (use a zf₃ send bg interval orbit rfl _ _ (.conjI Y YatI)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift (.conjR boundHead))))

def SeedRows.prefixed_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product args extended head pos : Fin m} {slot : Nat} {c : SeedCodes m}
    (rows : SeedRows Γ w z j b G product args slot c)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem head w)) (ht : Derives Γ (.mem product w))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot pos))
    (cell : Derives Γ (StructuralListSyntax.consCode w head product extended)) :
    SeedRows Γ w z j b G extended args (slot+1) c :=
  ⟨rows.toFamilyRows.prefixed_product zf hw hh ht num cell, rows.orbitFields, rows.origin, rows.freeCode, rows.selectedCode, rows.carrierCode, rows.firstStep, rows.secondStep, rows.background, rows.familyBackground, fun r => rows.familyParameters r⟩

/-- The orbit table raised under the same binder as the source names. -/
structure OrbitTableOpening {m} (Γ : Context m) (w z j b B oldNames oldFree ar bm fm names : Fin m) where
  images : Fin 10 → Fin m
  data : Derives Γ (ForcingWeakenedImages.data w ar j z b B oldNames oldFree images)
  boundMap : images 2 = bm
  freeMap : images 3 = fm
  result : names = images 8
  zeroIn : Derives Γ (.mem z ar)

theorem OrbitTableOpening.head_after_rename {m l} {Γ : Context m} {Δ : Context l}
    {w z j b B oldNames oldFree ar bm fm names x : Fin m} (o : OrbitTableOpening Γ w z j b B oldNames oldFree ar bm fm names)
    (r : Fin m → Fin l) (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (oldAt : Derives Δ (StructuralListFieldSyntax.field (r w) (r oldNames) (r z) (r x))) {y : Fin l}
    (ren : Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r bm) (r fm) (r z) (r b) (r z) (r B) (r x) y)) :
    Derives Δ (StructuralListFieldSyntax.field (r w) (r names) (r z) y) := by
  rw [o.result]
  have actual := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move o.data)
  exact .conjR (.impE (.conjR (ForcingWeakenedImages.bound_field_iff zf _ _ _ _ _ _ _ _ _ _ _ (r ∘ o.images) actual
    (move o.zeroIn) oldAt)) (by simpa only [Function.comp_apply, o.boundMap, o.freeMap] using ren))

def OrbitTableOpening.map {m l} {Γ : Context m} {Δ : Context l}
    {w z f b B T S ar bm fm names : Fin m} (o : OrbitTableOpening Γ w z f b B T S ar bm fm names)
    (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    OrbitTableOpening Δ (r w) (r z) (r f) (r b) (r B) (r T) (r S) (r ar) (r bm) (r fm) (r names) :=
  ⟨r ∘ o.images, of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move o.data),
    congrArg r o.boundMap, congrArg r o.freeMap, congrArg r o.result, move o.zeroIn⟩

theorem OrbitTableOpening.through_family {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f b B C K T S U V P Q last a a₂ a₃ ib jf ub uf vb vf i x y : Fin m}
    (first : OrbitTableOpening Γ w z f b B T S a ib jf U)
    (second : OrbitTableOpening Γ w z f B C U V a₂ ub uf P)
    (third : OrbitTableOpening Γ w z f C K P Q a₃ vb vf last)
    (i₁ : Derives Γ (.mem i a)) (i₂ : Derives Γ (.mem i a₂)) (i₃ : Derives Γ (.mem i a₃))
    (oldAt : Derives Γ (StructuralListFieldSyntax.field w T i x))
    (traced : Derives Γ (ForcingCollectionFamilyOpening.renamedThroughFamily w z b B C K ib jf ub uf vb vf x y)) :
    Derives Γ (StructuralListFieldSyntax.field w last i y) := by
  have mid := of_eq (congrArg (fun names => ForcingWeakenedImages.data w a₂ f z B C names V second.images) first.result) second.data
  have end_ := of_eq (congrArg (fun names => ForcingWeakenedImages.data w a₃ f z C K names Q third.images) second.result) third.data
  rw [third.result]
  exact field_through_family zf first.data mid end_ i₁ i₂ i₃ oldAt (by
    simpa only [first.boundMap, first.freeMap, second.boundMap, second.freeMap, third.boundMap, third.freeMap] using traced)

theorem OrbitTableOpening.trace_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f b B C K T S U V P Q last a a₂ a₃ ib jf ub uf vb vf i x : Fin m}
    (first : OrbitTableOpening Γ w z f b B T S a ib jf U)
    (second : OrbitTableOpening Γ w z f B C U V a₂ ub uf P)
    (third : OrbitTableOpening Γ w z f C K P Q a₃ vb vf last)
    (iw : Derives Γ (.mem i w)) (i₁ : Derives Γ (.mem i a)) (i₂ : Derives Γ (.mem i a₂)) (i₃ : Derives Γ (.mem i a₃))
    (oldAt : Derives Γ (StructuralListFieldSyntax.field w T i x)) :
    Derives Γ (returnedOperand w z b B C K ib jf ub uf vb vf last i x) := by
  have mid := of_eq (congrArg (fun names => ForcingWeakenedImages.data w a₂ f z B C names V second.images) first.result) second.data
  have end_ := of_eq (congrArg (fun names => ForcingWeakenedImages.data w a₃ f z C K names Q third.images) second.result) third.data
  have both := operand_through_family zf first.data mid end_ iw i₁ i₂ i₃ oldAt
  simpa only [first.boundMap, first.freeMap, second.boundMap, second.freeMap, third.boundMap, third.freeMap, third.result] using both

theorem OrbitTableOpening.shared_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b B srcT srcS ar srcNames T S a names bm fm idx : Fin m} {i : Nat}
    (src : OrbitTableOpening Γ w z f b B srcT srcS ar bm fm srcNames)
    (dst : OrbitTableOpening Γ w z j b B T S a bm fm names)
    (hz : Derives Γ (empty z)) (num : Derives Γ (SyntaxNumeralSyntax.numeral i idx))
    (inside : Derives Γ (.mem idx ar)) (before : Derives Γ (ForcingAtomicMonoImages.route i 0 w srcT T)) :
    Derives Γ (ForcingAtomicMonoImages.route i 0 w srcNames names) := by
  rw [src.result, dst.result]
  exact bound_route_after_opening zf src.data dst.data (dst.boundMap.trans src.boundMap.symm) (dst.freeMap.trans src.freeMap.symm)
    num hz inside dst.zeroIn before

theorem OrbitTableOpening.route_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b B oldNames oldFree ar names a T S idx : Fin m} {left : Fin 10 → Fin m} {i : Nat}
    (o : OrbitTableOpening Γ w z j b B oldNames oldFree ar (left 2) (left 3) names)
    (source : Derives Γ (ForcingWeakenedImages.data w a f z b B T S left))
    (hz : Derives Γ (empty z)) (num : Derives Γ (SyntaxNumeralSyntax.numeral i idx))
    (inside : Derives Γ (.mem idx a)) (atI : Derives Γ (ForcingAtomicMonoImages.route i 0 w T oldNames)) :
    Derives Γ (ForcingAtomicMonoImages.route i 0 w (left 8) names) := by
  rw [o.result]
  exact bound_route_after_opening zf source o.data o.boundMap o.freeMap num hz inside o.zeroIn atI

theorem SeedRows.with_parameter_orbit_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : SeedCodes m} {im : Fin 10 → Fin m}
    (rows : SeedRows Γ w z j b G product args slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ p : Fin 10 → Fin l, Derives Δ (ForcingWeakenedImages.data (r w) (r c.count) (r z) (r z) (r b) (r B) (r rows.params) (r rows.vFree) p) →
      ∀ active : SeedRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) (r (im 9)) slot (c.map r), active.params = p 8 →
      OrbitTableOpening Δ (r w) (r z) (r j) (r b) (r B) (r rows.iNames) (r rows.iFree) (r c.orbitArity) (r (im 2)) (r (im 3)) active.iNames → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine rows.toFamilyRows.with_orbit_table zf opening weak hz typed support num inside out ?_
  intro l Δ r zf₁ move v vb vf vRun y yb yf yRun i ib iff_ iRun p pRun pb pf active names yNames iNames iFree params
  have wide := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.freeCode)
  have selected := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.selectedCode)
  refine use r zf₁ move p pRun ⟨active, ?_, rows.origin.map r move, wide, selected, of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.carrierCode),
    of_eq (successor_rename _ _ r) (move rows.firstStep), of_eq (successor_rename _ _ r) (move rows.secondStep), ?_, ?_, ?_⟩ params
    ⟨i, iRun, ib, iff_, iNames, SyntaxNumerals.less zf₁ 0 2 (by decide) _ _ (of_eq (empty_rename _ r) (move hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.orbitWidth))⟩
  · intro pos
    rw [iFree]
    exact background_after_opening_at_maps (left := r ∘ im) (right := i) zf₁
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im r) (move opening)) iRun
      (ib ▸ .eqRefl _) (iff_ ▸ .eqRefl _) selected selected pos pos
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (rows.orbitFields pos)))
  · change LawBackground Δ (r w) (r z) (r c.freeArity) (r j) (r c.carrierSlot) (r B) (r (im 9))
      (r c.validOffset) (r c.validArity) active.vNames
    rw [names]
    exact (rows.background.map r move).shifted vRun
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im r) (move opening)) vb vf wide selected
  · change LawBackground Δ (r w) (r z) (r c.freeArity) (r j) (r c.carrierSlot) (r B) (r (im 9)) (r c.validOffset) (r c.familyArity) active.yNames
    rw [yNames]
    exact (rows.familyBackground.map r move).shifted yRun
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im r) (move opening)) yb yf wide selected
  · rw [params, yNames]
    intro d Ξ s
    exact LawParameters.raised (fun t => (rows.map r move).familyParameters t) yRun pRun
      (pb.trans (vb.trans yb.symm)) (pf.trans (vf.trans yf.symm)) s

theorem SeedRows.with_parameter_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : SeedCodes m} {im : Fin 10 → Fin m}
    (rows : SeedRows Γ w z j b G product args slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ p : Fin 10 → Fin l, Derives Δ (ForcingWeakenedImages.data (r w) (r c.count) (r z) (r z) (r b) (r B) (r rows.params) (r rows.vFree) p) →
      ∀ active : SeedRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) (r (im 9)) slot (c.map r), active.params = p 8 → Derives Δ (out.rename r)) :
    Derives Γ out :=
  rows.with_parameter_orbit_opening zf opening weak hz typed support num inside out
    (fun r fresh move p pRun active params _ => use r fresh move p pRun active params)

theorem SeedRows.with_opening {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B G W H product args ar ix : Fin m} {slot : Nat} {c : SeedCodes m} {im : Fin 10 → Fin m}
    (rows : SeedRows Γ w z j b G product args slot c)
    (opening : Derives Γ (ForcingWeakenedImages.data w ar j z b B product args im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w H z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B H W))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral slot ix)) (inside : Derives Γ (.mem ix ar))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      SeedRows Δ (r w) (r z) (r j) (r B) (r H) (r (im 8)) (r (im 9)) slot (c.map r) → Derives Δ (out.rename r)) :
    Derives Γ out :=
  rows.with_parameter_opening zf opening weak hz typed support num inside out
    (fun r zf₁ move _ _ active _ => use r zf₁ move active)

/-- In the initial source assignment, ν and the selected child are the two
    leading entries of the compact table used by the schema projections. -/
def compactSeedTable {m} (w child witness params width : Fin m) : Formula m :=
  existsMany 2 ((StructuralListSyntax.consCode (old 2 w) (old 2 child) (old 2 params) (slot 2 0)).conj
    ((StructuralListSyntax.consCode (old 2 w) (old 2 witness) (slot 2 0) (slot 2 1)).conj
      (StructuralListLengthSyntax.hasLength (old 2 w) (slot 2 1) (old 2 width))))

theorem SeedRows.compact_seed_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product args child witness : Fin m} {slotN : Nat} {c : SeedCodes m}
    (rows : SeedRows Γ w z j b G product args slotN c) (hw : Derives Γ (omega w))
    (childNat : Derives Γ (.mem child w)) (witnessNat : Derives Γ (.mem witness w)) :
    Derives Γ (compactSeedTable w child witness rows.params c.validOffset) := by
  let out := compactSeedTable w child witness rows.params c.validOffset
  have hn := Derives.conjL (.conjL (.conjR (.conjR rows.tuple)))
  have len := Derives.conjR (.conjL (.conjR (.conjR rows.tuple)))
  refine eliminate_objects zf 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (StructuralListSyntax.consCode (r w) (r child) (r rows.params) (x 0)))
    (StructuralConsCore.exists_cons zf _ _ _ hw childNat hn) out ?_
  intro l Δ r x zf₁ move first
  have wt := of_eq (omega_rename _ r) (move hw)
  have small := StructuralListLengthConstruct.cons_length zf₁ _ _ _ _ _ _ wt (move childNat) (.conjR first)
    (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ r) (move len))
    (of_eq (successor_rename _ _ r) (move rows.firstStep))
  refine eliminate_objects zf₁ 1 (fun s y => (Formula.mem (y 0) (s (r w))).conj
    (StructuralListSyntax.consCode (s (r w)) (s (r witness)) (s (x 0)) (y 0)))
    (StructuralConsCore.exists_cons zf₁ _ _ _ wt (move witnessNat) (.conjL first)) (out.rename r) ?_
  intro k Θ s y zf₂ lift second
  let e := s ∘ r
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (lift (move pr))
  have length := StructuralListLengthConstruct.cons_length zf₂ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw))
    (pass witnessNat) (.conjR second) (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ s) (lift small))
    (of_eq (successor_rename _ _ e) (pass rows.secondStep))
  apply of_eq (rename_comp out r s).symm
  unfold out compactSeedTable
  rw [existsMany_rename]
  let values : Fin 2 → Fin k := fun i => if i.val = 0 then s (x 0) else y 0
  have atChild : values 0 = s (x 0) := rfl
  have atWitness : values 1 = y 0 := rfl
  apply HornBinderRules.intro_many 2 _ values
  simpa only [Formula.rename, StructuralListSyntax.consCode_rename, StructuralListLengthSyntax.hasLength_rename,
    lift_old, lift_slot, assign_old, assign_slot, e, Function.comp_apply, atChild, atWitness] using
    Derives.conjI (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (lift (.conjR first))) (.conjI (.conjR second) length)

/-- Open the compact assignment and the parent cell before reading the two schema laws. -/
theorem SeedRows.with_initial_operands {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product args child witness parent : Fin m} {slotN : Nat} {c : SeedCodes m}
    (rows : SeedRows Γ w z j b G product args slotN c) (hw : Derives Γ (omega w))
    (cn : Derives Γ (.mem child w)) (wn : Derives Γ (.mem witness w))
    (parents : Derives Γ (parentTuple w z b rows.params parent)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → ∀ small K head : Fin l,
      ForcingCollectionFields.Pair Δ (r w) (r child) (r witness) (r rows.params) small K →
      Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r c.validOffset)) →
      Derives Δ (StructuralListSyntax.consCode (r w) head (r rows.params) (r parent)) →
      Derives Δ (.mem head (r w)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 1 (fun r x => (SyntaxTermSyntax.term (r w) (r z) (r b) (x 0)).conj
    (StructuralListSyntax.consCode (r w) (x 0) (r rows.params) (r parent))) parents out ?_
  intro l Δ r x zf₁ move head
  let raised := rows.map r move
  have wt := of_eq (omega_rename _ r) (move hw)
  refine eliminate_objects zf₁ 2 (fun s y => (StructuralListSyntax.consCode (s (r w)) (s (r child)) (s raised.params) (y 0)).conj
    ((StructuralListSyntax.consCode (s (r w)) (s (r witness)) (y 0) (y 1)).conj
      (StructuralListLengthSyntax.hasLength (s (r w)) (y 1) (s (r c.validOffset)))))
    (raised.compact_seed_table zf₁ wt (move cn) (move wn)) (out.rename r) ?_
  intro d Θ s y zf₂ lift compact
  let e := s ∘ r
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (lift (move pr))
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass (y 0) (y 1) (s (x 0))
    ⟨pass (.conjL (.conjL (.conjR (.conjR rows.tuple)))), StructuralConsCore.range zf₂ _ _ _ _ (of_eq (omega_rename _ e) (pass hw)) (.conjL compact),
      .conjL compact, .conjL (.conjR compact)⟩ (.conjR (.conjR compact))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (lift (.conjR head)))
    (lift (SyntaxTerms.range zf₁ _ _ _ _ wt (.conjL head))))

/-- The seed receives one background for the V interval and both substitutions. -/
def AtInitialBackground {m} (Γ : Context m) (w z f j K b args offset ar names S condition : Fin m) (out : Formula m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
    ∀ (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r b) (r args)) (parent : Fin l),
    BackgroundInterval Δ (r w) (r offset) (r ar) (r names) bg.base →
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) bg.base (r j) parent bg.base) →
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) bg.base (r j) (r condition) (r S)) →
    Derives Δ (out.rename r)

theorem SeedRows.with_initial_background {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b G product args f S condition : Fin m} {slot : Nat} {c : SeedCodes m}
    (rows : SeedRows Γ w z j b G product args slot c)
    (hw : Derives Γ (omega w)) (width : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (source : Derives Γ (termList w f z b S)) (cond : Derives Γ (StructuralListFieldSyntax.field w S j condition))
    (fields : ProductBackground Γ w S args) (carrier : Derives Γ (ForcingAtomicMonoImages.route 40 33 w S args))
    (out : Formula m) (use : AtInitialBackground Γ w z c.freeArity j c.carrierSlot b args c.validOffset c.validArity rows.vNames S condition out) :
    Derives Γ out := by
  let A := termList w.castSucc (Fin.last m) z.castSucc b.castSucc S.castSucc
  have atWidth (a : Fin m) : A.instantiate a = termList w a z b S := by
    simp only [A, Formula.instantiate, termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have typed := of_eq (atWidth c.freeArity) (Derives.eqSubst A (SyntaxNumerals.unique zf 42 _ _ width rows.freeCode)
    (of_eq (atWidth f).symm source))
  refine rows.background.run id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) out ?_
  intro l Δ r zf₁ move bg interval
  have wt := of_eq (omega_rename _ r) (move hw)
  have full := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.freeCode)
  have sel := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.selectedCode)
  have rt := bg.runtime_replacement zf₁ wt full sel (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move rows.carrierCode))
    (of_eq (termList_rename _ _ _ _ _ r) (move typed)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move cond))
    (fields.map r move) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move carrier))
  refine eliminate_objects zf₁ 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s bg.base) (s (r j)) (x 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ wt (SyntaxNumerals.range zf₁ 41 _ _ wt sel)) (out.rename r) ?_
  intro n Θ s x zf₂ lift parent
  let e := s ∘ r
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (lift (move pr))
  let next := bg.map s lift
  have n41 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass rows.selectedCode)
  have n42 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass rows.freeCode)
  have om := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r s).symm
  apply use e zf₂ pass next (x 0) ?_
    (ForcingReflexiveImages.replacement_at_current_field zf₂ _ _ _ _ _ _ _ om (SyntaxNumerals.range zf₂ 41 _ _ om n41)
      (SyntaxNumerals.less zf₂ 41 42 (by decide) _ _ n41 n42) next.typed (.conjR parent))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (lift rt))
  intro d Ξ t pos i value zf₃ step
  exact interval (t ∘ s) pos i value zf₃ (fun pr => of_eq (rename_comp _ s t) (step (lift pr)))

/-- The product-density assignment through the same V, Y and I openings. -/
structure ProductTableTrace {m} (Γ : Context m) (w z j b B C K ar T S vI vJ yI yJ iI iJ : Fin m) where
  v : Fin 10 → Fin m
  y : Fin 10 → Fin m
  i : Fin 10 → Fin m
  vBound : v 2 = vI
  vFree : v 3 = vJ
  yBound : y 2 = yI
  yFree : y 3 = yJ
  iBound : i 2 = iI
  iFree : i 3 = iJ
  atV : Derives Γ (ForcingWeakenedImages.data w ar j z b B T S v)
  atY : Derives Γ (ForcingWeakenedImages.data w ar j z B C (v 8) (v 9) y)
  atI : Derives Γ (ForcingWeakenedImages.data w ar j z C K (y 8) (y 9) i)

def ValidLawAtBound {m} (Γ : Context m) (w z B C K a T S matrix copy raw G iY kY iI kI familyTable productTable : Fin m) (origin : ParameterOrigin m)
    (close : ∀ {n}, Context n → (Fin m → Fin n) → Fin n → Fin n → Prop) :=
  ∀ {n} {Θ : Context n} (s : Fin m → Fin n) (y i : Fin 10 → Fin n) (Q : Fin n), ZFContext.Evidence Θ →
      (∀ {P}, Derives Γ P → Derives Θ (P.rename s)) →
      y 2 = s iY → y 3 = s kY → i 2 = s iI → i 3 = s kI →
      Derives Θ (ForcingWeakenedImages.data (s w) (s a) (s z) (s z) (s B) (s C)
        (s T) (s S) y) →
      Derives Θ (ForcingWeakenedImages.data (s w) (s a) (s z) (s z) (s C) (s K)
        (y 8) (y 9) i) →
      ForcingCollectionFamilyOpening.FamilyLaw Θ (s w) (s z) (s a) (s K) (i 8) (i 9)
        (s matrix) (s copy) (s raw) Q (s G) pointEquation →
      ∀ parameters : BoundParameters Θ (s w) (s z) (s B) (s C) (s K) (s a) (s T)
        (s S) (y 9) (i 8) (origin.map s) (y 2) (y 3) (i 2) (i 3),
      Derives Θ (ForcingAtomicMonoImages.route 1 0 (s w) (s familyTable) (i 8)) →
      Derives Θ (ForcingAtomicMonoImages.route 1 0 (s w) (i 8) (s productTable)) →
      close Θ s (i 8) (parameters.bound 8)

private def ValidLawOnTrace {m} (Γ : Context m) (w z B C K a T S matrix copy raw G iY kY iI kI familyTable
    j b ar productTable productArgs vI vJ : Fin m) (origin : ParameterOrigin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
    ∀ trace : ProductTableTrace Δ (r w) (r z) (r j) (r b) (r B) (r C) (r K) (r ar) (r productTable) (r productArgs)
      (r vI) (r vJ) (r iY) (r kY) (r iI) (r kI),
      ∀ out : Formula l, ValidLawAtBound Δ (r w) (r z) (r B) (r C) (r K) (r a) (r T) (r S) (r matrix) (r copy) (r raw) (r G) (r iY) (r kY) (r iI) (r kI) (r familyTable) (trace.i 8) (origin.map r)
        (fun Θ s _ _ => Derives Θ (out.rename s)) → Derives Δ out

private theorem valid_law_at_bound {m} {Γ : Context m} {w z B C K a T S matrix copy raw Q G Y I : Fin m}
    (law : ForcingCollectionFamilyOpening.FamilyLaw Γ w z a B T S matrix copy raw Q G pointEquation)
    {a₁ f₁ T₁ S₁ a₂ f₂ T₂ S₂ : Fin m} {v u : Fin 10 → Fin m}
    (ry : Derives Γ (ForcingWeakenedImages.data w a₁ f₁ z B C T₁ S₁ v)) (gy : OpenGuard Γ w z B C G Y)
    (ty : Derives Γ (formulaCode w Y z C))
    (ri : Derives Γ (ForcingWeakenedImages.data w a₂ f₂ z C K T₂ S₂ u)) (gi : OpenGuard Γ w z C K gy.localGuard I)
    (ti : Derives Γ (formulaCode w I z K)) (hz : Derives Γ (empty z)) {origin : ParameterOrigin m}
    (params : OpenValidParameters Γ w z B a T origin)
    {fa fT fS Yname one : Fin m} {fy : Fin 10 → Fin m}
    (family : Derives Γ (ForcingWeakenedImages.data w fa z z C K fT fS fy))
    (sameB : fy 2 = u 2) (sameF : fy 3 = u 3)
    (cell : Derives Γ (StructuralListSyntax.consCode w Yname (v 8) fT)) (yn : Derives Γ (.mem Yname w))
    (oneAt : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (oneIn : Derives Γ (.mem one fa))
    (zeroAtValid : Derives Γ (.mem z a)) (zeroAtFamily : Derives Γ (.mem z a₁))
    (common : Derives Γ (ForcingAtomicMonoImages.route 0 0 w T₁ T))
    {j b ar productTable productArgs vI vJ : Fin m}
    (productRange : Derives Γ (.mem z ar)) (validRange : Derives Γ (.mem one a))
    (initialProduct : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (rows : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → rows 2 = r vI → rows 3 = r vJ →
      Derives Δ (ForcingWeakenedImages.data (r w) (r ar) (r j) (r z) (r b) (r B) (r productTable) (r productArgs) rows) →
      Derives Δ (ForcingAtomicMonoImages.route 1 0 (r w) (r T) (rows 8))) :
    ValidLawOnTrace Γ w z B C K a T S matrix copy raw gi.localGuard (v 2) (v 3) (u 2) (u 3) (fy 8) j b ar productTable productArgs vI vJ origin := by
  intro l Δ r zf move trace out use
  have atProduct := initialProduct r trace.v zf move trace.vBound trace.vFree trace.atV
  refine (law.map r move).with_raised zf (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move ry))
    (mapGuard gy r move) (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move ty)) out ?_
  intro k Ξ s y q zf₁ step y2 y3 yRows atY
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (step (move p))
  refine atY.with_raised zf₁ (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass ri))
    (mapGuard gi e pass) (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass ti))
    (out.rename s) ?_
  intro j Ω t i Q' zf₂ up i2 i3 iRows atI
  let f := t ∘ e
  let μ := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (up (pass pr))
  have fromΔ {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (up (step pr))
  have yy := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (up yRows)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have groundY := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v e) (pass ry)
  have agreed := bound_route_after_opening (src := 0) (dst := 0) zf₁ groundY yRows y2 y3 zero zero
    (pass zeroAtFamily) (pass zeroAtValid) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass common))
  have listY := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR groundY)))))
  have front := name_route_after_cons (u := 0) zf₁ (.conjL (.conjL groundY)) (pass yn) (.conjL (.conjL (.conjR (.conjR listY)))) zero
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass cell)) agreed
  have moved := bound_route_after_opening (left := f ∘ fy) (src := 1) (dst := 0) zf₂
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ fy f) (keep family)) iRows
    (i2.trans (congrArg f sameB.symm)) (i3.trans (congrArg f sameF.symm))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ f) (keep oneAt)) (of_eq (empty_rename _ f) (keep hz))
    (keep oneIn) (keep zeroAtValid) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ t) (up front))
  have xAtY := bound_route_after_opening (src := 1) (dst := 0) zf₁ yRows
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ trace.y s) (step trace.atY))
    ((congrArg s trace.yBound).trans y2.symm) ((congrArg s trace.yFree).trans y3.symm)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass oneAt)) zero (pass validRange) (pass productRange)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (step atProduct))
  have xAtI := bound_route_after_opening (src := 1) (dst := 0) zf₂ iRows
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ trace.i μ) (fromΔ trace.atI))
    ((congrArg μ trace.iBound).trans i2.symm) ((congrArg μ trace.iFree).trans i3.symm)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ f) (keep oneAt)) (of_eq (empty_rename _ f) (keep hz)) (keep validRange) (keep productRange)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ t) (up xAtY))
  apply of_eq (rename_comp out s t).symm
  refine params f zf₂ keep (out.rename μ) ?_
  intro b Ψ d zf₃ send atV
  refine parameters_at_bound zf₃ atV (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ d) (send yy))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ d) (send iRows)) ((out.rename μ).rename d) ?_
  intro k₁ Θ h zf₄ carry final
  let u := h ∘ d
  have fromI {F : Formula j} (pr : Derives Ω F) := of_eq (rename_comp F d h) (carry (send pr))
  apply of_eq (rename_comp (out.rename μ) d h).symm
  apply of_eq (rename_comp out μ u).symm
  exact use (u ∘ μ) (u ∘ t ∘ y) (u ∘ i) (u Q') zf₄ (fun pr => of_eq (rename_comp _ μ u) (fromI (fromΔ pr)))
    (congrArg (u ∘ t) y2) (congrArg (u ∘ t) y3) (congrArg u i2) (congrArg u i3)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ u) (fromI yy))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ u) (fromI iRows)) (atI.map u fromI) final
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (fromI moved))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (fromI xAtI))

/-- The same renamed Y occurs at zero in the family-law table and at one
    below I in the orbit table. The free-term maps are those of the I opening. -/
def familyFields {m} (w z one C K ib jf Y lawTable orbitTable term : Fin m) : Formula m :=
  (SyntaxRenameTermSyntax.renamed w ib jf z C z K Y term).conj
    ((StructuralListFieldSyntax.field w lawTable z term).conj (StructuralListFieldSyntax.field w orbitTable one term))

theorem familyFields_rename {m l} (w z one C K ib jf Y lawTable orbitTable term : Fin m) (r : Fin m → Fin l) :
    (familyFields w z one C K ib jf Y lawTable orbitTable term).rename r =
    familyFields (r w) (r z) (r one) (r C) (r K) (r ib) (r jf) (r Y) (r lawTable) (r orbitTable) (r term) := by
  simp only [familyFields, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, StructuralListFieldSyntax.field_rename]

def familyAtBound {m} (w z one C K ib jf Y lawTable orbitTable : Fin m) : Formula m := .ex
  (familyFields w.castSucc z.castSucc one.castSucc C.castSucc K.castSucc ib.castSucc jf.castSucc Y.castSucc
    lawTable.castSucc orbitTable.castSucc (Fin.last m))

theorem familyAtBound_rename {m l} (w z one C K ib jf Y lawTable orbitTable : Fin m) (r : Fin m → Fin l) :
    (familyAtBound w z one C K ib jf Y lawTable orbitTable).rename r =
    familyAtBound (r w) (r z) (r one) (r C) (r K) (r ib) (r jf) (r Y) (r lawTable) (r orbitTable) := by
  simp only [familyAtBound, Formula.rename, familyFields_rename, Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem common_family_in_bound {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j C one base args raw Q G Y fa fT fS : Fin m} {im : Fin 10 → Fin m}
    (I : OrbitName Γ w z j C one base args raw Q G)
    (sameBound : im 2 = I.images 2) (sameFree : im 3 = I.images 3)
    (law : Derives Γ (ForcingWeakenedImages.data w fa z z C I.scope fT fS im))
    (range : Derives Γ (.mem z fa)) (head : Derives Γ (StructuralListFieldSyntax.field w fT z Y))
    (oneAt : Derives Γ (successor one z)) (orbitHead : Derives Γ (StructuralListFieldSyntax.field w base z Y)) :
    Derives Γ (familyAtBound w z one C I.scope (I.images 2) (I.images 3) Y (im 8) (I.outputs 7)) := by
  have inputs := Derives.conjL I.opened
  have hw := Derives.conjL inputs
  have hz := Derives.conjL (.conjR inputs)
  have zw := SyntaxNumerals.range zf 0 _ _ hw hz
  have inOne := SyntaxIndexLiftOrder.zero_member zf _ _ _ _ hw zw oneAt hz
  let out := familyAtBound w z one C I.scope (I.images 2) (I.images 3) Y (im 8) (I.outputs 7)
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r (im 8)) (r z) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw zw) out ?_
  intro l Δ r v zf₁ move field
  let bind := I.map r move
  have ren := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (v 0) (r ∘ im)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move law)) (move range)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move head))
  have shift : Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (I.images 2)) (r (I.images 3)) (r z) (r C)
      (r z) (r I.scope) (r Y) (v 0)) := by
    simpa only [Function.comp_apply, sameBound, sameFree] using (Derives.impE (.conjL ren) (.conjI (move range) (.conjR field)))
  have other := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (v 0) bind.images
    (.conjL (.conjR bind.opened)) (move inOne) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move orbitHead))
  have lifted := Derives.conjR (Derives.impE (.conjR other) shift)
  have inp := Derives.conjL bind.opened
  have wt := Derives.conjL inp
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR inp))))))
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bind.opened
  have belowI := StructuralListFieldCons.successor_backward zf₁ _ _ _ _ _ _ _ wt (SyntaxTerms.range zf₁ _ _ _ _ wt term)
    read.tailNatural (move zw) (of_eq (successor_rename _ _ r) (move oneAt)) read.prefixed lifted
  apply of_eq (familyAtBound_rename _ _ _ _ _ _ _ _ _ _ r).symm
  apply Derives.exI (v 0)
  simp only [Formula.instantiate, familyFields_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI shift (.conjI (.conjR field) belowI)

/-- Scope, local hypothesis and the two substitution maps of one actual opening. -/
structure QueryOpening (m : Nat) where
  scope : Fin m
  localGuard : Fin m
  boundMap : Fin m
  freeMap : Fin m
  term : Fin m

def QueryOpening.map {m l} (p : QueryOpening m) (r : Fin m → Fin l) : QueryOpening l :=
  ⟨r p.scope, r p.localGuard, r p.boundMap, r p.freeMap, r p.term⟩

/-- The remaining forcing replay receives the two actual name-table shifts and
the native instance of the bound at the fresh family, all under the final guard. -/
def AfterFamilyBound {m} (Γ : Context m) (w z j b B C nil args i k i' k' G Y Bot
    familyArity familyTable familyArgs first second familyRaw productArity productTable productArgs
    validArity validTable validArgs validMatrix validCopy validRaw : Fin m) (origin : ParameterOrigin m)
    (atBound : ∀ {l}, Context l → (Fin m → Fin l) → QueryOpening l → Prop → Prop := fun _ _ _ rest => rest)
    (close : ∀ {l}, Context l → (Fin m → Fin l) → QueryOpening l → Fin l → Fin l → Fin l → FamilyCodes l → Fin l → Prop := fun Δ r I _ _ _ _ _ =>
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) I.scope I.localGuard (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (mid last : Fin 10 → Fin l) (child one table result : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    mid 2 = r i → mid 3 = r k → last 2 = r i' → last 3 = r k' →
    Derives Δ (ForcingWeakenedImages.data (r w) (r z) (r j) (r z) (r b) (r B) (r nil) (r args) mid) →
    Derives Δ (ForcingWeakenedImages.data (r w) (r z) (r j) (r z) (r B) (r C) (mid 8) (mid 9) last) →
    Derives Δ (PureQuotationSyntax.formula (quotedMatrix ForcingCollectionFamilyBound.nameFamilyBody) (r w) child) →
    Derives Δ (successor one (r z)) → Derives Δ (StructuralListSyntax.consCode (r w) (r Y) (last 8) table) →
    Derives Δ (substituted (r w) table (last 9) one (r j) (r z) (r C) child result) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r C) (r G) result) →
    ∀ {k₁} {Ξ : Context k₁} (s : Fin l → Fin k₁), ZFContext.Evidence Ξ →
      (∀ {P}, Derives Δ P → Derives Ξ (P.rename s)) →
      ∀ I : OrbitName Ξ (s (r w)) (s (r z)) (s (r j)) (s (r C)) (s one) (s table)
        (s (last 9)) (s child) (s result) (s (r G)),
        OrbitProperties Ξ (s (r w)) (s (r z)) (s (r j)) I.scope I.next (I.outputs 7) (I.images 9) (I.outputs 8) I.guard.localGuard →
        atBound Ξ (s ∘ r) ⟨I.scope, I.guard.localGuard, I.images 2, I.images 3, I.term⟩ (∀ {n} {Ω : Context n} (t : Fin k₁ → Fin n) (im : Fin 10 → Fin n) (q : Fin n),
          ZFContext.Evidence Ω → (∀ {P}, Derives Ξ P → Derives Ω (P.rename t)) →
          im 2 = t (I.images 2) → im 3 = t (I.images 3) →
          Derives Ω (ForcingWeakenedImages.data (t (s (r w))) (t (s (r familyArity))) (t (s (r z))) (t (s (r z)))
            (t (s (r C))) (t I.scope) (t (s (r familyTable))) (t (s (r familyArgs))) im) →
          ForcingCollectionFamilyOpening.FamilyLaw Ω (t (s (r w))) (t (s (r z))) (t (s (r familyArity))) (t I.scope)
            (im 8) (im 9) (t (s (r first))) (t (s (r second))) (t (s (r familyRaw))) q (t I.guard.localGuard) →
          ∀ family : Fin n, Derives Ω (familyFields (t (s (r w))) (t (s (r z))) (t (s one)) (t (s (r C))) (t I.scope)
            (t (I.images 2)) (t (I.images 3)) (t (s (r Y))) (im 8) (t (I.outputs 7)) family) →
          OrbitCover Ω (t (s (r w))) (t (s (r z))) (t (s (r j))) (t I.scope) (t I.next)
            (t (I.outputs 7)) (t (I.images 9)) (t I.guard.localGuard) →
          AtProductInBound Ω (t (s (r w))) (t (s (r z))) (t (s (r j))) (t (s (r b))) (t (s (r B)))
            (t (s (r C))) (t I.scope) (t (s (r productArity))) (t (s (r productTable))) (t (s (r productArgs)))
            (t I.guard.localGuard) (t (s (r Bot))) (t (s (r i))) (t (s (r k))) (t (s (r i'))) (t (s (r k')))
            (t (I.images 2)) (t (I.images 3))
            (fun Φ u arity table args => ValidLawAtBound Φ (u (t (s (r w)))) (u (t (s (r z)))) (u (t (s (r B)))) (u (t (s (r C)))) (u (t I.scope))
              (u (t (s (r validArity)))) (u (t (s (r validTable)))) (u (t (s (r validArgs)))) (u (t (s (r validMatrix)))) (u (t (s (r validCopy))))
              (u (t (s (r validRaw)))) (u (t I.guard.localGuard)) (u (t (s (r i')))) (u (t (s (r k')))) (u (t (I.images 2)))
              (u (t (I.images 3))) (u (im 8)) table (origin.map (u ∘ t ∘ s ∘ r))
              (fun Ψ h validNames params =>
                let orig := h ∘ u ∘ t ∘ s ∘ r
                let atI := h ∘ u ∘ t
                let codes : FamilyCodes _ := ⟨orig origin.count, orig validArity, orig familyArity, atI I.next,
                  orig validMatrix, orig validCopy, orig validRaw, orig first, orig second, orig familyRaw⟩
                { rows : FamilyRows Ψ (orig w) (orig z) (orig j) (atI I.scope) (atI I.guard.localGuard) (h table) 0 codes // rows.vNames = validNames ∧ rows.params = params ∧ rows.yNames = (h ∘ u) (im 8) ∧ rows.iFree = atI (I.images 9) ∧ rows.iNames = atI (I.outputs 7) } →
                close Ψ orig ((QueryOpening.mk I.scope I.guard.localGuard (I.images 2) (I.images 3) I.term).map atI)
                  (h arity) (h table) (h args) codes params)))

theorem refute_with_family_bound {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b B C nil args G V Y Bot a f T S a' f' T' S' : Fin m} {v u : Fin 10 → Fin m}
    (bound : Derives Γ (boundAtName w z j b nil args G)) (hz : Derives Γ (empty z))
    (rows : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (valid : OpenGuard Γ w z b B G V) (vType : Derives Γ (formulaCode w V z B))
    {F : Fin m} (familyRows : Derives Γ (ForcingWeakenedImages.data w a' f' z B C T' S' u))
    (g : OpenGuard Γ w z B C valid.localGuard F) (fType : Derives Γ (formulaCode w F z C))
    (fresh : Derives Γ (SyntaxTermSyntax.term w z C Y)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    {fa fT fS first second raw : Fin m}
    (law : ForcingCollectionFamilyOpening.FamilyLaw Γ w z fa C fT fS first second raw F g.localGuard)
    (familyRange : Derives Γ (.mem z fa)) (familyHead : Derives Γ (StructuralListFieldSyntax.field w fT z Y))
    {va vT vS vm vc vr : Fin m}
    (vLaw : ForcingCollectionFamilyOpening.FamilyLaw Γ w z va B vT vS vm vc vr V valid.localGuard pointEquation)
    {origin : ParameterOrigin m} (params : OpenValidParameters Γ w z B va vT origin)
    {oneY : Fin m} (familyCell : Derives Γ (StructuralListSyntax.consCode w Y (u 8) fT))
    (firstSlot : Derives Γ (SyntaxNumeralSyntax.numeral 1 oneY)) (inFamily : Derives Γ (.mem oneY fa))
    (inValid : Derives Γ (.mem z va)) (inDomain : Derives Γ (.mem z a'))
    (sameValid : Derives Γ (ForcingAtomicMonoImages.route 0 0 w T' vT))
    {pa pT pS validName : Fin m} (validCell : Derives Γ (StructuralListSyntax.consCode w validName (v 8) vT))
    (validNat : Derives Γ (.mem validName w)) (productRange : Derives Γ (.mem z pa)) (groundRange : Derives Γ (.mem z a))
    (oneInValid : Derives Γ (.mem oneY va)) (productOrigin : Derives Γ (ForcingAtomicMonoImages.route 0 0 w T pT))
    (entry : Derives Γ (productRoot w z j b pa pT pS G))
    (finish : AfterFamilyBound Γ w z j b B C nil args (v 2) (v 3) (u 2) (u 3) g.localGuard Y Bot
      fa fT fS first second raw pa pT pS va vT vS vm vc vr origin) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z C g.localGuard Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z C g.localGuard Bot
  refine with_bound_after_opening zf bound hz rows valid vType out ?_
  intro l Δ r mid zf₁ move m2 m3 first bound₁
  refine with_bound_after_opening zf₁ bound₁ (of_eq (empty_rename _ r) (move hz))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move familyRows)) (mapGuard g r move)
    (of_eq (formulaCode_rename _ _ _ _ r) (move fType)) (out.rename r) ?_
  intro k Ξ s last zf₂ up l2 l3 second bound₂
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (move p))
  apply of_eq (rename_comp out r s).symm
  refine with_bound_at_term zf₂ (of_eq (omega_rename _ e) (pass (.conjL (.conjL rows))))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass g.typed))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass fresh)) bound₂ (out.rename e) ?_
  intro n Θ t child one table result zf₃ step quote succ_ cell orbitHead actual positive
  let ρ := t ∘ e
  have keep {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (step (pass p))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ ρ).symm
  apply with_orbit_name zf₃ (of_eq (omega_rename _ ρ) (keep (.conjL (.conjL rows))))
    (of_eq (empty_rename _ ρ) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ ρ) (keep g.typed))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (keep bottom)) quote actual positive
  intro n₁ Λ d zf₄ openFurther I properties
  let σ := d ∘ ρ
  have carry {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P ρ d) (openFurther (keep p))
  have readI := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I.opened
  refine (law.map σ carry).with_raised zf₄ (.conjL (.conjR I.opened)) I.guard
    (of_eq (empty_rename _ σ) (carry hz)) (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ readI.query) _ ?_
  intro n₂ Ω lift im q zf₅ moveI sameTerms sameNames raised actualLaw
  apply of_eq (implication_rename _ _ _ _ _ _ lift).symm
  let ε := lift ∘ σ
  have fromStart {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F σ lift) (moveI (carry pr))
  have shared := common_family_in_bound zf₅ (I.map lift moveI) sameTerms sameNames raised (fromStart familyRange)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ε) (fromStart familyHead))
      (of_eq (successor_rename _ _ (lift ∘ d)) (of_eq (rename_comp _ d lift) (moveI (openFurther succ_))))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (lift ∘ d)) (of_eq (rename_comp _ d lift) (moveI (openFurther orbitHead))))
  refine eliminate_objects zf₅ 1 (fun h y => familyFields (h (ε w)) (h (ε z)) (h (lift (d one))) (h (ε C))
    (h (lift I.scope)) (h (lift (I.images 2))) (h (lift (I.images 3))) (h (ε Y)) (h (im 8)) (h (lift (I.outputs 7))) (y 0)) shared _ ?_
  intro n₆ Φ h term zf₆ forward fields
  let L := h ∘ lift
  let E := h ∘ ε
  have through {F : Formula n₁} (pr : Derives Λ F) := of_eq (rename_comp F lift h) (forward (moveI pr))
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F ε h) (forward (fromStart pr))
  apply of_eq (implication_rename _ _ _ _ _ _ h).symm
  refine product_through_openings zf₆ (of_eq (productRoot_rename _ _ _ _ _ _ _ _ E) (send entry))
    (of_eq (empty_rename _ E) (send hz))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ E) (send rows)) (mapGuard valid E send)
    (of_eq (formulaCode_rename _ _ _ _ E) (send vType))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ E) (send familyRows)) (mapGuard g E send)
    (of_eq (formulaCode_rename _ _ _ _ E) (send fType))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ L) (through (.conjL (.conjR I.opened))))
    (mapGuard I.guard L through)
    (of_eq (formulaCode_rename _ _ _ _ L) (through (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ readI.query))) ?_
  intro n₃ Ψ replayMap pv py pi zf₇ stepP vb vf yb yf ib jf prodV prodY prodI density
  refine valid_law_at_bound (vLaw.map E send)
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ E) (send familyRows))
      (mapGuard g E send) (of_eq (formulaCode_rename _ _ _ _ E) (send fType))
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ L) (through (.conjL (.conjR I.opened))))
      (mapGuard I.guard L through)
      (of_eq (formulaCode_rename _ _ _ _ L) (through (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ readI.query)))
      (of_eq (empty_rename _ E) (send hz)) (OpenValidParameters.map (o := origin) (@params) E send)
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ im h) (forward raised)) (congrArg h sameTerms) (congrArg h sameNames)
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ E) (send familyCell)) (send (SyntaxTerms.range zf _ _ _ _ (.conjL (.conjL rows)) fresh))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ E) (send firstSlot)) (send inFamily) (send inValid) (send inDomain)
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ E) (send sameValid)) (send productRange) (send oneInValid) (by
        intro nP ΨP rP cols zfP carryP bP fP productAtV
        let eP := rP ∘ E
        have fromBody {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F E rP) (carryP (send pr))
        have zeroP := of_eq (empty_rename _ eP) (fromBody hz)
        have groundP := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v eP) (fromBody rows)
        have same := bound_route_after_opening (src := 0) (dst := 0) zfP groundP productAtV bP fP zeroP zeroP
          (fromBody groundRange) (fromBody productRange) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ eP) (fromBody productOrigin))
        have tuple := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR groundP)))))
        exact name_route_after_cons (u := 0) zfP (.conjL (.conjL groundP)) (fromBody validNat) (.conjL (.conjL (.conjR (.conjR tuple)))) zeroP
          (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ eP) (fromBody validCell)) same) replayMap zf₇ stepP
    ⟨pv, py, pi, vb, vf, yb, yf, ib, jf, prodV, prodY, prodI⟩
    (implication (OriginalAxiomCodeTest.test false) (replayMap (E w)) (replayMap (E z)) (replayMap (L I.scope))
      (replayMap (L I.guard.localGuard)) (replayMap (E Bot))) ?_
  intro dim Θ' a vy vi qv zf₈ stepA y2 y3 i2 i3 yRun iRun lawV parameters vField xField
  apply of_eq (implication_rename _ _ _ _ _ _ a).symm
  refine finish ρ (t ∘ s ∘ mid) (t ∘ last) child one table result zf₃ keep
    (congrArg (t ∘ s) m2) (congrArg (t ∘ s) m3) (congrArg t l2) (congrArg t l3)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ (t ∘ s))
      (of_eq (rename_comp _ s t) (step (up first))))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (step second)) quote succ_ cell actual positive
    d zf₄ openFurther I properties L (h ∘ im) (h q) zf₆ through (congrArg h sameTerms) (congrArg h sameNames)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ h) (forward raised)) (actualLaw.map h forward)
    (term 0) fields (properties.cover.map L through) replayMap pv py pi zf₇ stepP vb vf yb yf ib jf prodV prodY prodI density
    a vy vi qv zf₈ stepA y2 y3 i2 i3 yRun iRun lawV parameters vField xField ?_
  let fromF := a ∘ replayMap
  let fromI := fromF ∘ L
  let fromOrigin := fromF ∘ E
  have atF {P : Formula n₆} (pr : Derives Φ P) := of_eq (rename_comp P replayMap a) (stepA (stepP pr))
  have atI {P : Formula n₁} (pr : Derives Λ P) := of_eq (rename_comp P L fromF) (atF (through pr))
  have from₀ {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P E fromF) (atF (send pr))
  have unit := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ fromOrigin) (from₀ firstSlot)
  have zero := of_eq (empty_rename _ fromOrigin) (from₀ hz)
  have oneI := SyntaxNumeralSyntax.intro_succ 0 _ _ zero
    (of_eq (successor_rename _ _ (fromI ∘ d)) (of_eq (rename_comp _ d fromI) (atI (openFurther succ_))))
  have twoI := SyntaxNumeralSyntax.intro_succ 1 _ _ oneI (of_eq (successor_rename _ _ fromI) (atI I.nextAt))
  have commonY := route_known_fields (a := 0) (b := 1) zf₈ (of_eq (omega_rename _ fromOrigin) (from₀ (.conjL (.conjL rows)))) zero oneI
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ fromF) (atF (.conjL (.conjR fields))))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ fromF) (atF (.conjR (.conjR fields))))
  have narrow := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR parameters.atBound)))))
  exact ⟨⟨fromOrigin oneY, unit, vi 8, vi 9, qv, fromF (h (im 8)), fromF (h (im 9)), fromF (h q),
    fromI (I.outputs 7), fromI (I.images 9), parameters.bound 8, lawV, (actualLaw.map h forward).map fromF atF,
    properties.cover.map fromI atI, narrow, (fun r' => parameters.fields r'), from₀ inValid, from₀ oneInValid, from₀ familyRange, from₀ inFamily,
    SyntaxNumerals.less zf₈ 1 2 (by decide) _ _ unit twoI, twoI, vField, xField, commonY⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The V membership law uses the two real cells V :: product :: ground.
    Its product term is read from the weakened product assignment. -/
def validIndexTable {m} (w z B valid tail mid law : Fin m) : Formula m :=
  existsMany 1 ((SyntaxTermSyntax.term (old 1 w) (old 1 z) (old 1 B) (slot 1 0)).conj
    ((StructuralListSyntax.consCode (old 1 w) (slot 1 0) (old 1 tail) (old 1 mid)).conj
      (StructuralListSyntax.consCode (old 1 w) (old 1 valid) (old 1 mid) (old 1 law))))

private theorem valid_index_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B n big ground nil product table valid law : Fin m} {v images : Fin 10 → Fin m}
    (inc : Derives Γ (successor big n)) (prodTerm : Derives Γ (SyntaxTermSyntax.term w z b product))
    (prodCell : Derives Γ (StructuralListSyntax.consCode w product ground table))
    (tailShift : Derives Γ (ForcingWeakenedImages.data w n z z b B ground nil v))
    (fullShift : Derives Γ (ForcingWeakenedImages.data w big z z b B table nil images))
    (validCell : Derives Γ (StructuralListSyntax.consCode w valid (images 8) law)) :
    Derives Γ (validIndexTable w z B valid (v 8) (images 8) law) := by
  have hw := Derives.conjL (.conjL fullShift)
  have typed : Derives Γ (termList w big z B (images 8)) := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR fullShift)))))
  refine ForcingExistOrderOpening.with_successor_table zf _ _ _ _ _ _ hw inc typed _ ?_
  intro l Δ r prod rest zf₁ move _ _ pair ht list
  have eqTail := ForcingWeakenedImages.bound_tail_agrees zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r ∘ v) (r ∘ images)
    (of_eq (successor_rename _ _ r) (move inc)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move prodTerm))
    ht list (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move prodCell)) pair
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move tailShift))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move fullShift))
  have cell := StructuralListCodeFields.tail_subst _ _ _ _ _ (eq_symm eqTail) pair
  unfold validIndexTable
  rw [existsMany_rename]
  apply HornBinderRules.intro_many 1 _ (fun _ => prod)
  simpa only [Formula.rename, SyntaxTermSyntax.term_rename, StructuralListSyntax.consCode_rename,
    lift_old, lift_slot, assign_old, assign_slot, Function.comp_apply] using
    (Derives.conjI ht (.conjI cell (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move validCell))))

private theorem with_parameter_witness {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w n z b B params nil I J wide : Fin m} (p : Derives Γ (raisedParameters w n z b B params nil I J wide))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (im : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r n) (r z) (r z) (r b) (r B) (r params) (r nil) im) →
      Derives Δ ((Formula.equal (im 2) (r I)).conj (.equal (im 3) (r J))) →
      Derives Δ (StructuralListCodeSyntax.agree (r w) (r n) (im 8) (r wide)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 10 (fun r im => (ForcingWeakenedImages.data (r w) (r n) (r z) (r z) (r b) (r B)
    (r params) (r nil) im).conj (((Formula.equal (im 2) (r I)).conj (.equal (im 3) (r J))).conj
      (StructuralListCodeSyntax.agree (r w) (r n) (im 8) (r wide)))) p out ?_
  intro l Δ r im zf₁ move h
  exact use r im zf₁ move (.conjL h) (.conjL (.conjR h)) (.conjR (.conjR h))

private theorem open_valid_parameters {m} {Γ : Context m} {w z width big a B D nil params n b P nilAtP I J V mid law : Fin m}
    {v : Fin 10 → Fin m}
    (product : Derives Γ (raisedParameters w n z b P params nil I J D))
    (shift : Derives Γ (ForcingWeakenedImages.data w width z z P B D nilAtP v))
    (lt : Derives Γ (.mem n width)) (s₀ : Derives Γ (successor big width)) (s₁ : Derives Γ (successor a big))
    (valid : Derives Γ (SyntaxTermSyntax.term w z B V)) (cells : Derives Γ (validIndexTable w z B V (v 8) mid law)) :
    OpenValidParameters Γ w z B a law ⟨n,params,nil,b,P,nilAtP,I,J,v 2,v 3,width,v 8⟩ := by
  intro l Δ r zf move out use
  refine with_parameter_witness zf (of_eq (raisedParameters_rename _ _ _ _ _ _ _ _ _ _ r) (move product)) out ?_
  intro k Ξ s im zf₁ lift first firstMaps front
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have typed : Derives Ξ (termList (e w) (e n) (e z) (e P) (im 8)) :=
    .conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR first)))))
  have atV := raise_parameter_prefix zf₁ (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass shift))
    (pass lt) typed front
  refine with_parameter_witness zf₁ atV (out.rename s) ?_
  intro j Ω t vm zf₂ up second vMaps atTail
  let f := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (up (pass h))
  have equation : Derives Ω (validIndexTable (f w) (f z) (f B) (f V) (f (v 8)) (f mid) (f law)) := by
    simpa only [validIndexTable, existsMany_rename, Formula.rename, SyntaxTermSyntax.term_rename, StructuralListSyntax.consCode_rename,
      lift_old, lift_slot, f, Function.comp_apply] using keep cells
  refine eliminate_objects zf₂ 1 (fun u x => (SyntaxTermSyntax.term (u (f w)) (u (f z)) (u (f B)) (x 0)).conj
    ((StructuralListSyntax.consCode (u (f w)) (x 0) (u (f (v 8))) (u (f mid))).conj
      (StructuralListSyntax.consCode (u (f w)) (u (f V)) (u (f mid)) (u (f law))))) equation ((out.rename s).rename t) ?_
  intro d Θ u x zf₃ carry pair
  let g := u ∘ f
  let h := u ∘ t
  have fromΓ {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F f u) (carry (keep pr))
  have fromX {F : Formula k} (pr : Derives Ξ F) := of_eq (rename_comp F t u) (carry (up pr))
  have whole := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ g) (fromΓ shift)
  have hw := Derives.conjL (.conjL whole)
  have wideTyped : Derives Θ (termList (g w) (g width) (g z) (g B) (g (v 8))) := .conjL
    (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR whole)))))
  have rows : ForcingCollectionFields.Pair Θ (g w) (x 0) (g V) (g (v 8)) (g mid) (g law) :=
    ⟨.conjL (.conjL (.conjR (.conjR wideTyped))), StructuralConsCore.range zf₃ _ _ _ _ hw (.conjL (.conjR pair)),
      .conjL (.conjR pair), .conjR (.conjR pair)⟩
  apply of_eq (rename_comp (out.rename s) t u).symm
  apply of_eq (rename_comp out s h).symm
  refine use (h ∘ s) zf₃ (fun pr => of_eq (rename_comp _ s h) (fromX (lift pr))) ?_
  refine ⟨h ∘ im, u ∘ vm, of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ h) (fromX first),
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ u) (carry second), fromX firstMaps, carry vMaps, fromΓ lt,
    of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ u) (carry atTail), ?_⟩
  intro m' Λ r'
  exact LawParameters.of_cells hw (fromX (.conjL typed)) (.conjL wideTyped) (fromΓ lt)
    (of_eq (successor_rename _ _ g) (fromΓ s₀)) (of_eq (successor_rename _ _ g) (fromΓ s₁)) rows
    (SyntaxTerms.range zf₃ _ _ _ _ hw (.conjL pair))
    (SyntaxTerms.range zf₃ _ _ _ _ hw (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ g) (fromΓ valid)))
    (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ u) (carry atTail)) r'

private theorem parameter_count_lt {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z n size width : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem n w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size)) (widthAt : Derives Γ (NaturalAdditionSyntax.sum w n size width)) :
    Derives Γ (.mem n width) := by
  have zero := OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic zf).base.extensionality hw hz
  exact Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf _ _ _ _ _ _ hw zero
    (SyntaxNumerals.range zf 42 _ _ hw hf) hn (ZFArithmetic.add_zero zf _ _ _ hw hn hz) widthAt))
    (SyntaxNumerals.less zf 0 42 (by decide) _ _ hz hf)

theorem product_parameter_assignment {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nil args raw Q G width pred full D n params size : Fin m} {sc : Fin 4 → Fin m}
    (p : ProductApplication Γ w z j b nil args raw Q G width pred full D nil sc (quotedMatrix indexProductBody))
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (widthAt : Derives Γ (NaturalAdditionSyntax.sum w n size width))
    (tuple : Derives Γ (termList w n z b params)) (orig : Derives Γ (StructuralListCodeSyntax.agree w n params D)) :
    Derives Γ (raisedParameters w n z b p.scope params nil (p.groundImages 2) (p.groundImages 3) (p.groundImages 8)) := by
  have hw := Derives.conjL (.conjL p.shifted)
  have hn := Derives.conjL tuple
  exact raise_parameter_prefix zf p.shifted (parameter_count_lt zf hw hz hn hf widthAt) tuple orig

def AfterValidIndices {m} {Γ : Context m} {w z j b nil args raw Q G count pred full D : Fin m}
    {scopes : Fin 4 → Fin m}
    (p : ProductApplication Γ w z j b nil args raw Q G count pred full D nil scopes (quotedMatrix indexProductBody))
    (n params witnessRaw witness Bot : Fin m) (leaves : ForcingCollectionSeeds.LeafEvidence m)
    (atValid : ∀ {l}, Context l → (Fin m → Fin l) → Fin l → Fin l → (Fin 10 → Fin l) → Prop → Prop :=
      fun _ _ _ _ _ rest => rest)
    (atBound : ∀ {l}, Context l → (Fin m → Fin l) → QueryOpening l → QueryOpening l → QueryOpening l → Prop → Prop :=
      fun _ _ _ _ _ rest => rest)
    (close : ∀ {l}, Context l → (Fin m → Fin l) → QueryOpening l → QueryOpening l → QueryOpening l →
      Fin l → Fin l → Fin l → FamilyCodes l → Fin l → Prop :=
      fun Δ r _ _ I _ _ _ _ _ => Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) I.scope I.localGuard (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (equation next one scope name : Fin l)
    (images : Fin 10 → Fin l) (outputs : Fin 9 → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (HornExprSyntax.graph filteredEquation (r w)
      (ForcingSchemaSeparation.ParentInputs (r p.ground.matrix) (r p.ground.copy)) equation) →
    Derives Δ (ForcingFreshParentOpening.quantifiedData false (r w) (r z) (r p.arity) (r z) next
      (r p.scope) one scope name (r p.table) (r (p.groundImages 9)) (r p.body) equation (r p.result) images outputs) →
    (g : OpenGuard Δ (r w) (r z) (r p.scope) scope (r p.localGuard) (outputs 8)) →
    ForcingCollectionFamilyOpening.FamilyLaw Δ (r w) (r z) next scope (outputs 7) (images 9)
      (r p.ground.matrix) (r p.ground.copy) equation (outputs 8) g.localGuard pointEquation →
    atValid Δ r scope g.localGuard images (∀ {q} {Θ : Context q} (t : Fin l → Fin q) (v : Fin 10 → Fin q), ZFContext.Evidence Θ →
    (∀ {F}, Derives Δ F → Derives Θ (F.rename t)) → v 2 = t (images 2) → v 3 = t (images 3) →
    Derives Θ (ForcingWeakenedImages.data (t (r w)) (t (r count)) (t (r z)) (t (r z))
      (t (r p.scope)) (t scope) (t (r (p.groundImages 8))) (t (r (p.groundImages 9))) v) →
    Derives Θ (validIndexTable (t (r w)) (t (r z)) (t scope) (t name) (v 8) (t (images 8)) (t (outputs 7))) →
    ∀ (first second : Fin q),
    Derives Θ (SchemaAxiomCompilation.compiledMatrix 1 (t (r w)) (t (r count)) (t (r z))
      (t (r witnessRaw)) first (t ∘ r ∘ scopes)) →
    Derives Θ (SchemaAxiomCompilation.compiledMatrix 2 (t (r w)) (t (r count)) (t (r z))
      (t (r witnessRaw)) second (t ∘ r ∘ scopes)) →
    Derives Θ (ForcingCollectionSites.projections (t (r w)) (t (r z)) (t (r count)) (t (r witness))
      (t (r p.ground.matrix)) first (t ∘ r ∘ scopes)) →
    ForcingCollectionFamilyOpening.AtValidWitness Θ (t (r w)) (t (r z)) (t (r p.ground.matrix))
      (t (r p.ground.copy)) first second (t (r count)) (t (r witness)) (t ∘ r ∘ scopes)
      (leaves.map (t ∘ r)) →
    ∀ d : DomainImplication Θ (t (r w)) (t (r z)) (t scope) (t (r count)) first second (v 8) (v 9) (t name),
      ForcingCollectionFamilyOpening.AtFamily d (t g.localGuard) (t (r Bot))
        (fun Δ u C Y G last alpha Ytable child => AfterFamilyBound Δ (u (t (r w))) (u (t (r z))) (u (t (r j)))
          (u (t (r p.scope))) (u (t scope)) C (u (t (r (p.images 8)))) (u (t (r (p.images 9))))
          (u (t (images 2))) (u (t (images 3))) (last 2) (last 3) G Y (u (t (r Bot))) alpha Ytable (last 9)
          (u first) (u second) child (u (t (r p.one))) (u (t (r (p.outputs 7)))) (u (t (r (p.images 9))))
          (u (t next)) (u (t (outputs 7))) (u (t (images 9))) (u (t (r p.ground.matrix))) (u (t (r p.ground.copy)))
          (u (t equation)) ⟨u (t (r n)), u (t (r params)), u (t (r nil)), u (t (r b)), u (t (r p.scope)),
            u (t (r (p.groundImages 9))), u (t (r (p.groundImages 2))), u (t (r (p.groundImages 3))), u (v 2), u (v 3), u (t (r count)), u (v 8)⟩
          (fun Ξ h I rest => atBound Ξ (h ∘ u ∘ t ∘ r)
            ((QueryOpening.mk scope g.localGuard (images 2) (images 3) name).map (h ∘ u ∘ t))
            ((QueryOpening.mk C G (last 2) (last 3) Y).map h) I rest)
          (fun Ξ h I arity productTable productArgs codes paramsAtI => close Ξ (h ∘ u ∘ t ∘ r)
            ((QueryOpening.mk scope g.localGuard (images 2) (images 3) name).map (h ∘ u ∘ t))
            ((QueryOpening.mk C G (last 2) (last 3) Y).map h) I arity productTable productArgs codes paramsAtI)))

/-- Open the valid subset, specialize Collection at that fresh set and hand
its totality implication to the consumer under the same local membership guard. -/
theorem Applied.refute_at_collection {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count valid witness D nil : Fin m} {gs : Fin 4 → Fin m}
    (g : Applied Γ w z b count valid witness D nil gs) (j args G Q bare Bot : Fin m)
    (direct : ForcingCollectionAssignment.DirectQuery) (chain : Derives Γ (SchemaIndexSyntax.chain count gs))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hG : Derives Γ (formulaCode w G z b)) (hBare : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil args z j z b bare Q))
    (parent : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot)) (bind : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w witness valid))
    {inner both seedGuard seedMatrix : Fin m}
    (childHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w inner witness))
    (conditionHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w both inner))
    (joinedSeed : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w seedGuard seedMatrix both))
    {narrowCount params size : Fin m} (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 size))
    (widthAt : Derives Γ (NaturalAdditionSyntax.sum w narrowCount size count)) (tuple : Derives Γ (termList w narrowCount z b params))
    (paramAgree : Derives Γ (StructuralListCodeSyntax.agree w narrowCount params D))
    {leaves : ForcingCollectionSeeds.LeafEvidence m}
    (readLeaves : ForcingCollectionSeeds.ReadLeaves Γ w z (gs 3) seedGuard seedMatrix leaves)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw prod : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ p : ProductApplication Δ (r w) (r z) (r j) (r b) (r nil) (r args) raw prod (r G)
        (r count) (r g.validRaw) (r g.validAxiom) (r D) (r nil) (r ∘ gs) (quotedMatrix indexProductBody),
      Derives Δ (raisedParameters (r w) (r narrowCount) (r z) (r b) p.scope (r params) (r nil)
        (p.groundImages 2) (p.groundImages 3) (p.groundImages 8)) →
      AfterValidIndices p (r narrowCount) (r params) (r g.witnessRaw) (r witness) (r Bot)
        (leaves.map r)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  refine g.refute_at_valid_indices hZ j args G Q bare Bot hw hz hj hG hBare query parent bottom ?_
  intro l Δ r raw prod zf move p
  have productParams := product_parameter_assignment zf p (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move widthAt))
    (of_eq (termList_rename _ _ _ _ _ r) (move tuple)) (of_eq (StructuralListCodeSyntax.agree_rename _ _ _ _ r) (move paramAgree))
  have base := of_eq (boundAtName_rename _ _ _ _ _ _ _ r)
    (move (bound_at_parent hZ w z j b nil args G bare Q hw hz hj hG hBare query parent))
  let productGuard : OpenGuard Δ (r w) (r z) (r b) p.scope (r G) (p.outputs 8) :=
    ⟨p.extra, p.localGuard, p.weakened, p.joined, p.typed, p.propertyProof⟩
  have productBody := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p.opened
  have boundProduct := bound_at_opening zf base (of_eq (empty_rename _ r) (move hz))
    (.conjL (.conjR p.opened)) productGuard (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ productBody.query)
  intro k Ξ s equation next one scope name images outputs zf₁ lift graph opening guard member
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (lift (move h))
  have typed : Derives Ξ (SyntaxTermSyntax.term (e w) (e z) scope name) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL opening)))))))
  refine (g.collect.map e pass).at_valid_term zf₁ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift p.shifted))
    (.conjL (.conjR opening)) typed _ ?_
  intro q Θ t v zf₂ up left right shifted first second firstRow secondRow domain
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) : Derives Θ (F.rename u) :=
    of_eq (rename_comp F e t) (up (pass h))
  have queryAt := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opening
  have hω := of_eq (omega_rename _ u) (keep hw)
  have h0 := of_eq (empty_rename _ u) (keep hz)
  have hG₁ := of_eq (formulaCode_rename _ _ _ _ t) (up guard.typed)
  have sites := ForcingCollectionSites.derive zf₂ (u w) (u z) (u count) (u valid) (u witness) (u g.validRaw)
    (u g.witnessRaw) (t (s p.ground.matrix)) first (u ∘ gs) hω
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep bind))
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep g.validBody))
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep g.witnessBody))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ (t ∘ s))
      (of_eq (rename_comp _ s t) (up (lift p.ground.matrixRow)))) firstRow
  have firstNat := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 1 _ _ _ _ _ _ firstRow))
  have secondNat := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 2 _ _ _ _ _ _ secondRow))
  have cEnv : Derives Θ (HornExprSyntax.environmentNat 3 (u w) (ForcingSchemaSeparation.ParentInputs first second)) :=
    .conjI firstNat (.conjI secondNat (.conjI secondNat (.impI (.hyp (Or.inl rfl)))))
  have arityNat := Derives.conjL (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ p.query)))
  have sepRange := SyntaxIndexLiftOrder.zero_member zf₂ (u w) (t (s p.arity)) (t next) (u z) hω (up (lift arityNat))
    (of_eq (successor_rename _ _ t) (up (.conjL (.conjR (.conjR (.conjL opening)))))) h0
  have input := Derives.conjL shifted
  have countNat := Derives.conjL (.conjL (.conjR (.conjR input)))
  have colRange := SyntaxIndexLiftOrder.zero_member zf₂ (u w) (u count) domain.next (u z) hω countNat domain.successor h0
  have validNat := SyntaxTerms.range zf₁ _ _ _ _ (of_eq (omega_rename _ e) (pass hw)) typed
  have sepField := StructuralListFieldCons.zero_value zf₂ _ _ _ _ _ hω (up validNat) (up queryAt.tailNatural)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (up queryAt.prefixed)) h0
  have newEnc := Derives.conjR (.conjR (.conjR (.conjR shifted)))
  have tailNat := Derives.conjL (.conjL (.conjR (.conjL newEnc)))
  have colField := StructuralListFieldCons.zero_value zf₂ _ _ _ _ _ hω (up validNat) tailNat domain.assignment h0
  have productTerm := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL p.opened)))))))
  have lists := ForcingCollectionColumns.domain_lists zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ v (t ∘ images)
    (of_eq (successor_rename _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (up (lift p.nextScope))))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (up (lift productTerm))))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (up typed))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (up (lift p.atProduct))))
    shifted (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (up (.conjL (.conjR opening))))
    domain.assignment (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (up queryAt.prefixed))
  have witnessHead := ForcingCollectionSites.witness_head zf₂ (u w) (u z) (u count) (u g.witnessRaw)
    (u witness) (t (s p.ground.matrix)) first second (u ∘ gs) hω sites
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep g.witnessBody)) secondRow
  have sc := of_eq (SchemaIndexSyntax.chain_rename _ _ u) (keep chain)
  have arityEq := OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic zf₂).base.extensionality
    (of_eq (successor_rename _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (up (lift p.nextScope)))) (.conjL sc)
  have sepBase := InstantiateBinderGeometry.successor_point zf₂ _ _ _ _ arityEq (.conjL (.conjR sc))
    (of_eq (successor_rename _ _ t) (up (.conjL (.conjR (.conjR (.conjL opening))))))
  have commonRows := ForcingCollectionAssignment.common_matrix zf₂ _ _ _ _ _ _ (u ∘ gs) hω firstRow secondRow
  have total := ForcingCollectionTotality.from_equation zf₂ domain (t (s p.ground.matrix)) (t (s p.ground.copy))
    (t next) (t (outputs 7)) (t (images 9)) (t equation) (t (outputs 8)) (t guard.localGuard) hω h0 hG₁
    (of_eq (HornExprSyntax.environmentNat_rename _ _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (up (lift p.equation_inputs)))) cEnv sepRange colRange sepField colField
    (of_eq (HornExprSyntax.graph_rename _ _ _ _ t) (up graph)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (up queryAt.query))
    (of_eq (implication_rename _ _ _ _ _ _ t) (up guard.propertyProof)) direct (u g.witnessRaw) (u ∘ gs) lists commonRows sc sepBase witnessHead
  apply of_eq (implication_rename _ _ _ _ _ _ t).symm
  refine ForcingCollectionFamilyOpening.refute_at_family zf₂ domain firstRow secondRow (t guard.localGuard) (u Bot)
    hω h0 hG₁ (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ u) (keep bottom)) total ?_
  intro n Ω a child targetChild alpha familyOne C Y extra G im os zf₃ descend source target rec typedY opened weak joined hG₃ property lookup
  let τ := a ∘ t
  let μ := τ ∘ s
  have fromValid {P : Formula k} (pr : Derives Ξ P) := of_eq (rename_comp P t a) (descend (up pr))
  have fromProduct {P : Formula l} (pr : Derives Δ P) := of_eq (rename_comp P s τ) (fromValid (lift pr))
  let validGuard := mapGuard guard τ fromValid
  let familyGuard : OpenGuard Ω (a (u w)) (a (u z)) (a (t scope)) C (a (t guard.localGuard)) (os 8) :=
    ⟨extra, G, weak, joined, hG₃, property⟩
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened
  let validLaw : ForcingCollectionFamilyOpening.FamilyLaw Ξ (e w) (e z) next scope (outputs 7) (images 9)
      (s p.ground.matrix) (s p.ground.copy) equation (outputs 8) guard.localGuard pointEquation :=
    ⟨of_eq (HornExprSyntax.environmentNat_rename _ _ _ s) (lift p.equation_inputs), graph, queryAt.query, guard.propertyProof⟩
  have fromP {F : Formula l} (hF : Derives Δ F) := of_eq (rename_comp F s t) (up (lift hF))
  have prodTerm : Derives Δ (SyntaxTermSyntax.term (r w) (r z) p.scope p.term) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL p.opened)))))))
  have cells := valid_index_table zf₂ (of_eq (successor_rename _ _ (t ∘ s)) (fromP p.nextScope))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (t ∘ s)) (fromP prodTerm))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (t ∘ s)) (fromP p.atProduct)) shifted
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (up (.conjL (.conjR opening))))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (up queryAt.prefixed))
  let origin : ParameterOrigin q := ⟨u narrowCount, u params, u nil, u b, t (s p.scope), t (s (p.groundImages 9)),
    t (s (p.groundImages 2)), t (s (p.groundImages 3)), v 2, v 3, u count, v 8⟩
  have vParams : OpenValidParameters Θ (u w) (u z) (t scope) (t next) (t (outputs 7)) origin := by
    intro d₁ Ξ₁ r₁
    exact open_valid_parameters (of_eq (raisedParameters_rename _ _ _ _ _ _ _ _ _ _ (t ∘ s)) (fromP productParams)) shifted
      (keep (parameter_count_lt hZ hw hz (.conjL tuple) hf widthAt))
      (of_eq (successor_rename _ _ (t ∘ s)) (fromP p.nextScope))
      (of_eq (successor_rename _ _ t) (up (.conjL (.conjR (.conjR (.conjL opening))))))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (up typed)) cells r₁
  have zeroAt := of_eq (empty_rename _ a) (descend h0)
  have omAt := of_eq (omega_rename _ a) (descend hω)
  have ys := Derives.conjL (.conjR (.conjR (.conjR (.conjL opened))))
  have unitAt := SyntaxNumeralSyntax.intro_succ 0 _ _ zeroAt ys
  have scopeNat := Derives.conjL (.conjL (.conjR (.conjR (.conjL (.conjL (.conjR opened))))))
  have insideY := SyntaxIndexLiftOrder.successor_member zf₃ _ _ _ _ _ omAt (SyntaxNumerals.range zf₃ 0 _ _ omAt zeroAt)
    scopeNat (descend colRange) ys (.conjL (.conjR (.conjR (.conjL opened))))
  have start := route_known_fields (a := 0) (b := 0) zf₂ hω h0 h0 colField sepField
  have wtP := of_eq (omega_rename _ r) (move hw)
  have ztP := of_eq (empty_rename _ r) (move hz)
  have xNat := SyntaxTerms.range zf _ _ _ _ wtP prodTerm
  have pNames := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR p.shifted)))))
  have xGround := StructuralListFieldCons.zero_value zf _ _ _ _ _ wtP xNat (.conjL (.conjL (.conjR (.conjR pNames)))) p.atProduct ztP
  have xOrbit := StructuralListFieldCons.zero_value zf _ _ _ _ _ wtP xNat productBody.tailNatural productBody.prefixed ztP
  have xRoute := route_known_fields (a := 0) (b := 0) zf wtP ztP ztP xGround xOrbit
  have prodIn := SyntaxIndexLiftOrder.zero_member zf _ _ _ _ wtP (SyntaxNumerals.range zf 0 _ _ wtP ztP) (.conjL (.conjR (.conjR (.conjL p.opened)))) ztP
  have groundIn := SyntaxIndexLiftOrder.zero_member zf _ _ _ _ wtP (.conjL pNames) p.nextScope ztP
  have validOne := SyntaxIndexLiftOrder.successor_member zf₃ _ _ _ _ _ omAt (SyntaxNumerals.range zf₃ 0 _ _ omAt zeroAt) (fromProduct arityNat)
    (fromProduct groundIn) ys (of_eq (successor_rename _ _ τ) (fromValid (.conjL (.conjR (.conjR (.conjL opening))))))
  refine refute_with_family_bound zf₃
    (of_eq (boundAtName_rename _ _ _ _ _ _ _ μ) (fromProduct boundProduct))
    (of_eq (empty_rename _ a) (descend h0))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ τ) (fromValid (.conjL (.conjR opening))))
    validGuard (of_eq (formulaCode_rename _ _ _ _ τ)
      (fromValid (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ queryAt.query)))
    (.conjL (.conjR opened)) familyGuard
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query) typedY
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ a) (descend (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ u) (keep bottom)))) lookup
    (SyntaxIndexLiftOrder.zero_member zf₃ _ _ _ _ (of_eq (omega_rename _ a) (descend hω))
      (.conjL (.conjL (.conjR (.conjR (.conjL (.conjL (.conjR opened))))))) (.conjL (.conjR (.conjR (.conjL opened))))
      (of_eq (empty_rename _ a) (descend h0)))
    (StructuralListFieldCons.zero_value zf₃ _ _ _ _ _ (of_eq (omega_rename _ a) (descend hω))
      (SyntaxTerms.range zf₃ _ _ _ _ (of_eq (omega_rename _ a) (descend hω)) typedY)
      read.tailNatural read.prefixed (of_eq (empty_rename _ a) (descend h0)))
    (validLaw.map τ fromValid) (OpenValidParameters.map (o := origin) (@vParams) a descend)
    read.prefixed unitAt insideY (descend sepRange) (descend colRange) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ a) (descend start))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ τ) (fromValid queryAt.prefixed)) (fromValid validNat)
    (fromProduct prodIn) (fromProduct groundIn) validOne (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ μ) (fromProduct xRoute))
    (of_eq (productRoot_rename _ _ _ _ _ _ _ _ μ) (fromProduct (product_root zf p.toProductWitness))) ?_
  intro nNext nextContext nextMap
  exact use r raw prod zf move p productParams s equation next one scope name images outputs zf₁ lift graph opening guard validLaw
    t v zf₂ up left right shifted cells first second firstRow secondRow sites
    (ForcingCollectionFamilyOpening.at_valid_witness (first := first) (copy := t (s p.ground.copy))
      (leaves := leaves.map u) direct hω h0 witnessHead
      (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep g.witnessBody)) secondRow sc
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep childHead))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep conditionHead))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ u) (keep joinedSeed))
      (ForcingCollectionSeeds.ReadLeaves.map (leaves := @leaves) (@readLeaves) u @keep)) domain
    a child targetChild alpha familyOne C Y extra G im os zf₃ descend source target rec typedY opened weak joined hG₃ property lookup nextMap

def map_schemas {m l} {Γ : Context m} {Δ : Context l} {w z n guard matrix : Fin m} {sc : Fin 4 → Fin m}
    (h : ForcingCollectionSeeds.SeedSchemas Γ w z n guard matrix sc) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ForcingCollectionSeeds.SeedSchemas Δ (r w) (r z) (r n) (r guard) (r matrix) (r ∘ sc) :=
  ⟨r h.body, r h.inner, r h.witness, r h.valid,
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move h.conjunction),
    of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move h.bindCondition),
    of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move h.bindChild),
    of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move h.bindWitness),
    of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ r) (move h.collection),
    of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ r) (move h.separation)⟩

def map_row {k m l} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m}
    (row : ForcingCollectionSeeds.GroundRow Γ H w z f j n matrix sc) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ForcingCollectionSeeds.GroundRow Δ H (r w) (r z) (r f) (r j) (r n) (r matrix) (r ∘ sc) :=
  ⟨r row.count, r ∘ row.gs, r row.two, r row.four, r row.rawGuard, move row.countNat,
    of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.parameters),
    of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain),
    of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.width),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.twoCode), move row.twoInScope,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.fourCode),
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move row.quoted),
    row.guard.map r move, row.redirect.map r move, row.body.map r move, map_schemas row.schemas r move⟩

/-- Read the common forty system fields on the ground parameter suffix and
    the independently produced name-domain assignment used for I. -/
theorem parent_background {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b old K parent whole graph args base condition : Fin m}
    (domain : Derives Γ (ForcingExistDomainImages.data 40 w f j z b old K parent whole graph args))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b old j condition base)) (u : Fin 40) :
    Derives Γ (ForcingAtomicMonoImages.route u.val u.val w base args) := by
  have input := Derives.conjL domain
  have kCode := Derives.conjL (.conjR input)
  have jCode := Derives.conjL (.conjR (.conjR input))
  have fCode := Derives.conjL (.conjR (.conjR (.conjR input)))
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i t value zf₁ move hi ht actual
  have jf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move jCode)
  have ff := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move fCode)
  have kf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move kCode)
  have iu := u.isLt
  have other := SyntaxNumerals.different zf₁ u.val 41 (by omega) _ _ hi jf
  have law := ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ value
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move update))
    (SyntaxNumerals.less zf₁ u.val 42 (by omega) _ _ hi ff)
  have fromOld : Derives Δ (StructuralListFieldSyntax.field (r w) (r old) i value) := by
    apply Derives.disjE (.impE (.conjL law) actual)
    · exact .botE (.impE (add other _) (.conjL (.hyp (Or.inl rfl))))
    · exact .conjR (.hyp (Or.inl rfl))
  have dst := ForcingExistDomainImages.field_iff zf₁ _ _ _ _ _ _ _ _ _ _ _ t value
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move domain))
    (SyntaxNumerals.less zf₁ u.val 41 (by omega) _ _ ht jf)
  exact .impE (.conjR dst) (.disjR (.conjI (SyntaxNumerals.different zf₁ u.val 40 (by omega) _ _ ht kf)
    (StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf₁ u.val _ _ hi ht) fromOld)))

private def diagonalMember : PureSyntaxQuotation.Fm (fo_bound_context 1) (fo_bound_context 41) :=
  .rel .membership (.cons (.bvar .here) (.cons (.fvar (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (33 : Fin 41))) .nil))

private theorem diagonal_member_tree : PureSyntaxQuotation.formulaTree diagonalMember = ForcingCollectionPoint.memberTree false 33 :=
  quoted_carrier_tree (33 : Fin 41)

private theorem diagonal_source (R : Formula 42) : ForcingExistDomainSource.source (boundNameDiagonalFor R) =
    .forallE .set (.imp diagonalMember (diagonalOrderQuote R)) := rfl

private theorem diagonal_antecedent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b S K I whole graph args nil G q A head code M : Fin m}
    (c : OrbitClause diagonalMember (diagonalOrderQuote ForcingTargetTheory.constructibleOrder) Γ w z j b z nil args G q)
    (argsAt : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S K I whole graph args))
    (aligned : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (opened : Derives Γ (ForcingGuardOpening.result false ForcingTargetTheory.constructibleOrder w z f b q S A head code M))
    (positive : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G M))
    (hz : Derives Γ (empty z)) : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.ante) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G c.ante
  have hw := Derives.conjL (.conjL argsAt)
  have hk := Derives.conjL (.conjR (.conjL argsAt))
  have hj := Derives.conjL (.conjR (.conjR (.conjL argsAt)))
  have atQ := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  refine ForcingPPLeaf.with_carrier_alignment zf _ _ _ _ _ aligned out ?_
  intro l Δ r i carrier zf₁ move fields
  have base := Derives.conjL fields
  have num := Derives.conjL base
  have kCode := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hk)
  have jCode := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)
  have atArgs := Derives.impE (.conjR (ForcingExistDomainImages.field_iff zf₁ _ _ _ _ _ _ _ _ _ _ _ i carrier
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move argsAt))
    (SyntaxNumerals.less zf₁ 33 41 (by decide) _ _ num jCode)))
    (.disjR (.conjI (SyntaxNumerals.different zf₁ 33 40 (by decide) _ _ num kCode) (.conjL (.conjR base))))
  have member := ForcingDensityGuards.read_opened_member zf₁ ForcingTargetTheory.constructibleOrder _ _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) kCode (.conjR (.conjR base))
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move opened))
  refine eliminate_objects zf₁ 1 (fun s v => (SyntaxAtomSyntax.zeroScalar (s (r w)) (v 0)).conj
    (SyntaxAtomSyntax.memberCode (s (r w)) (v 0) (s (r q)) (s carrier) (s (r M)))) member (out.rename r) ?_
  intro n Θ s v zf₂ lift actual
  let e := s ∘ r
  have pass {P : Formula m} (hp : Derives Γ P) := of_eq (rename_comp P r s) (lift (move hp))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have row := ForcingCollectionPoint.quoted_member_at zf₂ false 33 wt (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift num)) (.conjL actual)
    (of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (e w) (e c.rawA)) diagonal_member_tree)
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass c.left)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass (.conjL (.conjR c.parts))))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atQ))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift atArgs))
  have eq := SyntaxConstructors.unique zf₂ 3 2 _ _ _ _ wt (.conjR actual) row
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eq (of_eq (implication_rename _ _ _ _ _ _ e) (pass positive))))

private theorem diagonal_consequent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b S K I whole graph args nil G q F A head code O : Fin m}
    (c : OrbitClause diagonalMember (diagonalOrderQuote ForcingTargetTheory.constructibleOrder) Γ w z j b z nil args G q)
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S K I whole graph args))
    (aligned : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b S j q F))
    (opened : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      w z f b q F A head code O))
    (hz : Derives Γ (empty z)) (emptyTable : Derives Γ (termList w z z b nil))
    (proof : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G c.consequent)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G O
  have hw := Derives.conjL (.conjL values)
  have hk := Derives.conjL (.conjR (.conjL values))
  have hj := Derives.conjL (.conjR (.conjR (.conjL values)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjL values))))
  have finalCarrier := ForcingPPLeaf.carrier_alignment_at_replacement zf _ _ _ _ _ _ _ _ _ aligned replace
  have route (i : Fin 40) := parent_background zf values replace i
  have carrier := carrier_route zf hw hk finalCarrier (route 33)
  have atQ := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw c.termNat c.sourceTableNat c.cons hz
  have chosen : Derives Γ (StructuralListFieldSyntax.field w F j q) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace
      (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have selected := route_known_fields (a := 41) (b := 0) zf hw hj hz chosen atQ
  have one := SyntaxNumeralSyntax.intro_succ 0 _ _ hz c.succ_
  refine ForcingDensityGuards.with_direct_guard zf true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
    _ _ _ _ _ _ _ _ _ _ opened out ?_
  intro l Δ r n raw D zf₁ move num quoted forest atO
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have sourceHead := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 1 _ _ D 0 _ (r q) wt forest zt)) (.eqRefl _)
  have boundAt := route_known_fields (a := 0) (b := 0) zf₁ wt zt zt sourceHead (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atQ))
  have same := compare_diagonal_order_queries zf₁ ForcingTargetTheory.constructibleOrder wt zt
    (of_eq (termList_rename _ _ _ _ _ r) (move emptyTable)) num (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    boundAt (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (route i)))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move carrier))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move selected)) quoted
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.right)) atO
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move (.conjR (.conjR c.parts))))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same
    (of_eq (implication_rename _ _ _ _ _ _ r) (move proof)))

private theorem bound_preorder_template (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote (fun i : Fin 0 => i.castLE (Nat.le_add_left 0 41))
      (fun i => (boundPreorderSlots i).addNat 0) (ForcingPreorderCode.template R) =
      ForcingAtomicMonoImages.prefixQuote (n := 0) (k := 41) (ForcingExistDomainSource.source (boundNamePreorderFor R)) := by
  rw [ForcingPreorderCode.template_as_source, ForcingExistDomainSource.source, boundNamePreorderFor, Syntax.rename,
    ForcingAtomicMonoImages.prefix_as_routed, ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingPreorderCode.source R))
  funext i
  simp only [YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]

private theorem preorder_on_name_update {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b S K I whole graph args nil D F code P raw Q : Fin m}
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S K I whole graph args))
    (hz : Derives Γ (empty z)) (aligned : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b S j I F))
    (source : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template ForcingTargetTheory.constructibleOrder) w code))
    (atP : Derives Γ (substituted w D F z f z b code P))
    (quoted : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source boundNamePreorder) w raw))
    (atQ : Derives Γ (substituted w nil args z j z b raw Q)) : Derives Γ (.equal Q P) := by
  have hw := Derives.conjL (.conjL values)
  have hk := Derives.conjL (.conjR (.conjL values))
  have hj := Derives.conjL (.conjR (.conjR (.conjL values)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjL values))))
  have bg (i : Fin 40) := parent_background zf values update i
  have carrier := carrier_route zf hw hk (ForcingPPLeaf.carrier_alignment_at_replacement zf _ _ _ _ _ _ _ _ _ aligned update) (bg 33)
  have from_ : Derives Γ (StructuralListFieldSyntax.field w F j I) :=
    .impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ update
      (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have to_ : Derives Γ (StructuralListFieldSyntax.field w args K I) :=
    .impE (.conjR (ForcingExistDomainImages.field_iff zf _ _ _ _ _ _ _ _ _ _ _ _ _ values
      (SyntaxNumerals.less zf 40 41 (by decide) _ _ hk hj))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have named := route_known_fields (a := 41) (b := 40) zf hw hj hk from_ to_
  refine ForcingAtomicMonoImages.compare_routed_queries zf (id : Fin 0 → Fin 0) boundPreorderSlots _ _
    (bound_preorder_template _) hw hz (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atQ)))
    hz hf hz hj (fun i => i.elim0) ?_ source quoted atP atQ
  intro i
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun h => ?_) k) i
  · simpa only [boundPreorderSlots, Fin.lastCases_last, Fin.val_last] using named
  · simpa only [boundPreorderSlots, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last, show (33 : Fin 41).val = 33 by decide] using carrier
  · simpa only [boundPreorderSlots, Fin.lastCases_castSucc, Fin.val_castSucc] using bg h

/-- Prove the preorder at the runtime's actual query on the original free table. -/
theorem preorder_at_bound_name {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b S K I whole graph args nil bare Q G D code P : Fin m}
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S K I whole graph args))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil args z j z b bare Q))
    (root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (typed : Derives Γ (formulaCode w G z b)) (hz : Derives Γ (empty z))
    (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (source : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template ForcingTargetTheory.constructibleOrder) w code))
    (atP : Derives Γ (substituted w D S z f z b code P)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G P) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G P
  have hw := Derives.conjL (.conjL values)
  have hj := Derives.conjL (.conjR (.conjR (.conjL values)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjL values))))
  have lists := Derives.conjR (.conjR (.conjR (.conjR (.conjL values))))
  have input := SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ hw atP
  refine eliminate_objects zf 1 (fun r v => ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b)
    (r S) (r j) (r I) (v 0)) (ForcingReflexiveImages.exists_replacement zf _ _ _ _ _ _ _ hw (.conjL lists) (.conjR lists)) out ?_
  intro l Δ r F zf₁ move update
  have wt := of_eq (omega_rename _ r) (move hw)
  have sub := SyntaxMixedFormulaOutputInduction.actual_exists zf₁ (r w) (r D) (F 0) (r z) (r f) (r z) (r b) (r code) wt
    (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (move (.conjL input))) (.conjI
      (of_eq (termList_rename _ _ _ _ _ r) (move (.conjL (.conjR input)))) (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ update)))
  refine eliminate_objects zf₁ 1 (fun s v => substituted (s (r w)) (s (r D)) (s (F 0)) (s (r z)) (s (r f))
    (s (r z)) (s (r b)) (s (r code)) (v 0)) sub (out.rename r) ?_
  intro n Θ s v zf₂ lift atNew
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (lift (move h))
  have data_ := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (pass values)
  have updated := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (lift update)
  have src := of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass source)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have same := ForcingAtomicMonoImages.preorder_at_updated_column zf₂ ForcingTargetTheory.constructibleOrder
    _ _ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw)) zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass (.conjR lists)))
    updated src (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atP)) atNew
  apply of_eq (rename_comp out r s).symm
  refine ForcingSeparationConstructible.with_name_consequence_at_query zf₂ boundNamePreorder bound_name_preorder_native
    _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw)) zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quote))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass root)) (out.rename e) ?_
  intro n₁ Ξ t raw res zf₃ keep quoted atResult proved
  let g := t ∘ e
  have equal := preorder_on_name_update zf₃ (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (keep data_))
    (of_eq (empty_rename _ t) (keep zero)) (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ g)
      (of_eq (rename_comp _ e t) (keep (pass carrier))))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (keep updated))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (keep src)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (keep atNew)) quoted atResult
  exact of_eq (rename_comp out e t).symm (of_eq (implication_rename _ _ _ _ _ _ g).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_trans equal (eq_symm (keep same))) proved))

/-- Instantiate the actual bounding name's preorder law at the condition
    selected by the outer universal, and identify both compiled guard queries. -/
theorem diagonal_at_bound_name {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j b S K I whole graph args nil G q F bare Q A head code M hr cr O : Fin m}
    (values : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S K I whole graph args))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (query : Derives Γ (substituted w nil args z j z b bare Q))
    (root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (typed : Derives Γ (formulaCode w G z b)) (hz : Derives Γ (empty z)) (term : Derives Γ (SyntaxTermSyntax.term w z b q))
    (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b S j q F))
    (member : Derives Γ (ForcingGuardOpening.result false ForcingTargetTheory.constructibleOrder w z f b q S A head code M))
    (inP : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G M))
    (ord : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      w z f b q F A hr cr O)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G O) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G O
  have hw := Derives.conjL (.conjL values)
  have hj := Derives.conjL (.conjR (.conjR (.conjL values)))
  have emptyTable := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))
  refine ForcingSeparationConstructible.with_name_consequence_at_query zf boundNameDiagonal bound_name_diagonal_native
    _ _ _ _ _ _ _ _ _ hw hz hj typed quote query root out ?_
  intro l Δ r raw res zf₁ move diag atDiag positive
  refine with_orbit_clause diagonalMember (diagonalOrderQuote ForcingTargetTheory.constructibleOrder) zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move typed))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move term))
    (of_eq (congrArg (fun form => PureQuotationSyntax.formula form (r w) raw) (diagonal_source _)) diag) atDiag positive (out.rename r) ?_
  intro n Θ s zf₂ lift clause
  let e := s ∘ r
  have pass {P : Formula m} (hp : Derives Γ P) := of_eq (rename_comp P r s) (lift (move hp))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have data_ := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (pass values)
  have align := of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ e) (pass carrier)
  have ante := diagonal_antecedent zf₂ clause data_ align (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (pass member))
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass inP)) zt
  have cons := clause.apply_at zf₂ wt zt (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) ante
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm (diagonal_consequent zf₂ clause data_ align
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (pass replace))
    (of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (pass ord)) zt
    (of_eq (termList_rename _ _ _ _ _ e) (pass emptyTable)) cons))

theorem LawBackground.at_product {m} {Γ : Context m} {w z f j K b args offset next width names nil raw Q G pred full : Fin m}
    {gs : Fin 4 → Fin m} {form : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41)}
    (h : LawBackground Γ w z f j K b args offset width names)
    (p : ProductApplication Γ w z j b nil args raw Q G width pred full names nil gs form)
    (zf : ZFContext.Evidence Γ) (ho : Derives Γ (.mem offset w)) (step : Derives Γ (successor next offset))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) :
    LawBackground Γ w z f j K p.scope (p.images 9) next p.arity p.table := by
  have moved : LawBackground Γ w z f j K p.scope (p.images 9) offset width (p.groundImages 8) :=
    h.shifted p.shifted (.conjL (.conjR p.opened)) p.boundMap p.freeMap hf hj
  have hw := Derives.conjL (.conjL p.shifted)
  have lists := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR p.shifted)))))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL p.opened)))))))
  exact moved.prefixed hw ho (.conjL lists) step p.nextScope (SyntaxTerms.range zf _ _ _ _ hw term)
    (.conjL (.conjL (.conjR (.conjR lists)))) p.atProduct

theorem LawBackground.at_valid_opening {m} {Γ : Context m}
    {w z f j K b B args offset next a big names nil ar T one name src matrix parent : Fin m}
    {v orbit : Fin 10 → Fin m} {outputs : Fin 9 → Fin m} (h : LawBackground Γ w z f j K b args offset a names)
    (openV : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a z big b one B name names nil src matrix parent v outputs))
    (system : Derives Γ (ForcingWeakenedImages.data w ar j z b B T args orbit))
    (sameBound : v 2 = orbit 2) (sameFree : v 3 = orbit 3)
    (zf : ZFContext.Evidence Γ) (ho : Derives Γ (.mem offset w)) (step : Derives Γ (successor next offset))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) :
    LawBackground Γ w z f j K B (orbit 9) next big (outputs 7) := by
  have wide := Derives.conjL (.conjR openV)
  have hw := Derives.conjL (.conjL wide)
  have moved : LawBackground Γ w z f j K B (orbit 9) offset a (v 8) := h.shifted wide system sameBound sameFree hf hj
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL openV)))))))
  have data_ := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ openV
  exact moved.prefixed hw ho (.conjL (.conjL (.conjR (.conjR (.conjL wide))))) step (.conjL (.conjR (.conjR (.conjL openV))))
    (SyntaxTerms.range zf _ _ _ _ hw term) data_.tailNatural data_.prefixed

/-- The product changes scope; the ground Collection application then prefixes V.
    Keep the table used by the actual DomainImplication. -/
theorem with_valid_assignment {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nil args raw Q G width pred full T f K offset next B first second valid : Fin m}
    {gs : Fin 4 → Fin m} {ground system : Fin 10 → Fin m}
    (p : ProductApplication Γ w z j b nil args raw Q G width pred full T nil gs (quotedMatrix indexProductBody))
    (bg : OrbitBackground Γ w z f j K b args) (start : BackgroundInterval Γ w offset width T bg.base)
    (secondGround : Derives Γ (ForcingWeakenedImages.data w width z z p.scope B (p.groundImages 8) (p.groundImages 9) ground))
    (secondSystem : Derives Γ (ForcingWeakenedImages.data w z j z p.scope B (p.images 8) (p.images 9) system))
    (sameBound : ground 2 = system 2) (sameFree : ground 3 = system 3)
    (domain : DomainImplication Γ w z B width first second (ground 8) (ground 9) valid)
    (offsetNat : Derives Γ (.mem offset w)) (inc : Derives Γ (successor next offset))
    (validTerm : Derives Γ (SyntaxTermSyntax.term w z B valid))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ nextBg : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r B) (r (system 9)),
        BackgroundInterval Δ (r w) (r next) (r domain.next) (r domain.table) nextBg.base →
        Derives Δ (out.rename r)) : Derives Γ out := by
  refine bg.with_raised_table zf start p.shifted (.conjL (.conjR p.opened)) p.boundMap p.freeMap hf hj out ?_
  intro l Δ r zf₁ move productBg productInterval
  refine productBg.with_raised_table zf₁ productInterval
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move secondGround))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move secondSystem))
    (congrArg r sameBound) (congrArg r sameFree) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) (out.rename r) ?_
  intro n Θ s zf₂ lift validBg validInterval
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (keep (.conjL (.conjL secondGround)))
  have lists := Derives.conjL (.conjR (.conjR (.conjL secondGround)))
  have images := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR secondGround))))
  apply of_eq (rename_comp out r s).symm
  apply use e zf₂ keep validBg
  intro k Ξ t
  exact validInterval.prefixed wt (keep offsetNat) (keep (.conjL lists)) (of_eq (successor_rename _ _ e) (keep inc))
    (of_eq (successor_rename _ _ e) (keep domain.successor))
    (SyntaxTerms.range zf₂ _ _ _ _ wt (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (keep validTerm)))
    (keep (.conjL (.conjL (.conjR (.conjR (.conjL images)))))) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e)
      (keep domain.assignment)) t

/-- Prefix the actual collected Y, then move its family-law assignment through
    the opening of I. Its table starts exactly where the fixed index is inserted. -/
theorem with_bound_family_assignment {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j f K B a big T nil raw body Q G Ytable boundRaw boundQ boundG orbitArity : Fin m}
    {offset next headWidth orbitTable params : Fin m} {system law : Fin 10 → Fin m}
    (Y : ForcingCollectionFamilyOpening.PositiveOpening Γ w z a big B T nil raw body Q G)
    (systemShift : Derives Γ (ForcingWeakenedImages.data w headWidth j z B Y.scope orbitTable params system))
    (sameBound : Y.images 2 = system 2) (sameFree : Y.images 3 = system 3)
    (I : OrbitName Γ w z j Y.scope orbitArity Ytable (system 9) boundRaw boundQ boundG)
    (lawShift : Derives Γ (ForcingWeakenedImages.data w big z z Y.scope I.scope (Y.outputs 7) (Y.images 9) law))
    (boundAt : law 2 = I.images 2) (freeAt : law 3 = I.images 3)
    (bg : OrbitBackground Γ w z f j K B params) (start : BackgroundInterval Γ w offset a T bg.base)
    (offsetNat : Derives Γ (.mem offset w)) (inc : Derives Γ (successor next offset))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ atBound : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r I.scope) (r (I.images 9)),
        BackgroundInterval Δ (r w) (r next) (r big) (r (law 8)) atBound.base → Derives Δ (out.rename r)) : Derives Γ out := by
  have wide := Derives.conjL (.conjR Y.opened)
  refine bg.with_raised_table zf start wide systemShift sameBound sameFree hf hj out ?_
  intro l Δ r zf₁ move familyBg weakTable
  let opening := Y.map r move
  have data_ := Derives.conjL (.conjR opening.opened)
  have base := Derives.conjL opening.opened
  have wt := Derives.conjL base
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have op := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opening.opened
  have atY : BackgroundInterval Δ (r w) (r next) (r big) (r (Y.outputs 7)) familyBg.base :=
    weakTable.prefixed wt (move offsetNat) (.conjL (.conjL (.conjR (.conjR (.conjL data_)))))
      (of_eq (successor_rename _ _ r) (move inc)) (.conjL (.conjR (.conjR base)))
      (SyntaxTerms.range zf₁ _ _ _ _ wt term) op.tailNatural op.prefixed
  refine familyBg.with_raised_table zf₁ atY (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move lawShift))
    (.conjL (.conjR (I.map r move).opened)) (congrArg r boundAt) (congrArg r freeAt)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (out.rename r) ?_
  intro n Θ s zf₂ lift atBound lawTable
  exact of_eq (rename_comp out r s).symm
    (use (s ∘ r) zf₂ (fun h => of_eq (rename_comp _ r s) (lift (move h))) atBound (@lawTable))

/-- Follow the parent ground table through the product, the valid subset,
    the collected family, and its bounding name. The output is the assignment
    on which the family's actual universal law is instantiated at the index. -/
theorem with_assignment_at_bound {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z j b nil args raw Q G width pred full T f K offset offV offY B first second valid : Fin m}
    {gs : Fin 4 → Fin m} {ground system familySys law : Fin 10 → Fin m}
    (p : ProductApplication Γ w z j b nil args raw Q G width pred full T nil gs (quotedMatrix indexProductBody))
    (bg : OrbitBackground Γ w z f j K b args) (start : BackgroundInterval Γ w offset width T bg.base)
    (validGround : Derives Γ (ForcingWeakenedImages.data w width z z p.scope B (p.groundImages 8) (p.groundImages 9) ground))
    (validSys : Derives Γ (ForcingWeakenedImages.data w z j z p.scope B (p.images 8) (p.images 9) system))
    (vBound : ground 2 = system 2) (vFree : ground 3 = system 3)
    (d : DomainImplication Γ w z B width first second (ground 8) (ground 9) valid)
    {big child gV ar table boundRaw boundQ boundG : Fin m}
    (Y : ForcingCollectionFamilyOpening.PositiveOpening Γ w z d.next big B d.table (ground 9) d.right child d.family gV)
    (familySysAt : Derives Γ (ForcingWeakenedImages.data w z j z B Y.scope (system 8) (system 9) familySys))
    (yBound : Y.images 2 = familySys 2) (yFree : Y.images 3 = familySys 3)
    (I : OrbitName Γ w z j Y.scope ar table (familySys 9) boundRaw boundQ boundG)
    (lawAt : Derives Γ (ForcingWeakenedImages.data w big z z Y.scope I.scope (Y.outputs 7) (Y.images 9) law))
    (iBound : law 2 = I.images 2) (iFree : law 3 = I.images 3)
    (offsetNat : Derives Γ (.mem offset w)) (incV : Derives Γ (successor offV offset)) (incY : Derives Γ (successor offY offV))
    (validTerm : Derives Γ (SyntaxTermSyntax.term w z B valid))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      ∀ atBound : OrbitBackground Δ (r w) (r z) (r f) (r j) (r K) (r I.scope) (r (I.images 9)),
        BackgroundInterval Δ (r w) (r offY) (r big) (r (law 8)) atBound.base → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_valid_assignment zf p bg start validGround validSys vBound vFree d offsetNat incV validTerm hf hj out ?_
  intro l Δ r zf₁ move nextBg atValid
  have hw := of_eq (omega_rename _ r) (move (.conjL (.conjL p.shifted)))
  have above := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₁).base.extensionality hw
    (move offsetNat) (of_eq (successor_rename _ _ r) (move incV))
  refine with_bound_family_assignment zf₁ (Y.map r move)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move familySysAt))
    (congrArg r yBound) (congrArg r yFree) (I.map r move)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move lawAt))
    (congrArg r iBound) (congrArg r iFree) nextBg atValid above (of_eq (successor_rename _ _ r) (move incY))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (out.rename r) ?_
  intro n Θ s zf₂ lift boundBg atLaw
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) zf₂ (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) boundBg (@atLaw))



def AtGroundRow {m} {Γ : Context m} {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m}
    (row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j n matrix sc)
    (b D params nil args G Bot : Fin m) :=
  ∀ (g : Applied Γ w z b row.count row.schemas.valid row.schemas.witness D nil row.gs),
    ∀ {l} {Δ : Context l} (s : Fin m → Fin l) (raw prod : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename s)) →
    ∀ p : ProductApplication Δ (s w) (s z) (s j) (s b) (s nil) (s args) raw prod (s G) (s row.count)
      (s g.validRaw) (s g.validAxiom) (s D) (s nil) (s ∘ row.gs) (quotedMatrix indexProductBody),
      Derives Δ (raisedParameters (s w) (s n) (s z) (s b) p.scope (s params) (s nil)
        (p.groundImages 2) (p.groundImages 3) (p.groundImages 8)) →
      AfterValidIndices p (s n) (s params) (s g.witnessRaw) (s row.schemas.witness) (s Bot) (row.leafEvidence.map s)

def AtGroundAssignment {m} (Γ : Context m) (w z f j n matrix b D params nil args G Bot : Fin m) (sc : Fin 4 → Fin m) :=
  ∀ row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j n matrix sc,
    AtGroundRow row b D params nil args G Bot

/-- The remaining proof runs after the parent name has replaced the selected
condition slot and both ground schemas have been specialized at those fields. -/
def ParentCase {m} (Γ : Context m) (w z f j n matrix b old parent params nil args G Bot : Fin m)
    (sc : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (base D : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r old) (r j) (r parent) base) →
    Derives Δ (StructuralListCodeSyntax.agree (r w) (r n) (r params) D) →
    Derives Δ (StructuralListProjectionSyntax.iteration false (r w) D (r n) base) →
    (∀ i : Fin 40, Derives Δ (ForcingAtomicMonoImages.route i.val i.val (r w) base (r args))) →
    AtGroundAssignment Δ (r w) (r z) (r f) (r j) (r n) (r matrix) (r b) D (r params) (r nil) (r args) (r G) (r Bot) (r ∘ sc)

theorem from_parent_domain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (direct : ForcingCollectionAssignment.DirectQuery)
    (relocate : ForcingCollectionSeeds.DirectRelocation)
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m}
    (rows : ForcingCollectionSeeds.AtParent Γ ForcingTargetTheory.constructibleNameDomain w z f j n matrix sc)
    (b old K parent params nil bare whole graph args Q G Bot : Fin m)
    (hz : Derives Γ (empty z)) (atParent : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (typedG : Derives Γ (formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (arguments : Derives Γ (ForcingExistDomainImages.data 40 w f j z b old K parent whole graph args))
    (query : Derives Γ (substituted w nil args z j z b bare Q)) (tuple : Derives Γ (termList w n z b params))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ParentCase Γ w z f j n matrix b old parent params nil args G Bot sc) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Bot
  have input := Derives.conjL arguments
  have hw := Derives.conjL input
  have kCode := Derives.conjL (.conjR input)
  have jCode := Derives.conjL (.conjR (.conjR input))
  have fCode := Derives.conjL (.conjR (.conjR (.conjR input)))
  have table := Derives.conjL (.conjR (.conjR (.conjR (.conjR input))))
  have parentType := Derives.conjR (.conjR (.conjR (.conjR (.conjR input))))
  have nilTyped := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))

  refine eliminate_objects hZ 1 (fun r v => ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b)
    (r old) (r j) (r parent) (v 0))
    (ForcingReflexiveImages.exists_replacement hZ _ _ _ _ _ _ _ hw table parentType) out ?_
  intro l Δ r base zf move replaced
  refine rows r zf move (out.rename r) ?_
  intro k Ξ s zf₁ lift row
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (lift (move h))
  have replace := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (lift replaced)
  have size := Derives.conjR (.conjR (FormulaCodeProperties.guards w G z b typedG))
  refine of_eq (rename_comp out r s).symm ?_
  refine at_assignments zf₁ row (e b) (e params) (s (base 0)) (e nil) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (pass size) (of_eq (termList_rename _ _ _ _ _ e) (pass nilTyped))
    (of_eq (termList_rename _ _ _ _ _ e) (pass tuple)) (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ replace)
    (out.rename e) ?_
  intro q Θ t D zf₂ up prefix_ suffix applied
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) : Derives Θ (F.rename u) :=
    of_eq (rename_comp F e t) (up (pass h))
  refine of_eq (rename_comp out e t).symm ?_
  refine of_eq (implication_rename _ _ _ _ _ _ u).symm ?_
  exact applied.refute_at_collection zf₂ (u j) (u args) (u G) (u Q) (u bare) (u Bot)
    direct (of_eq (SchemaIndexSyntax.chain_rename _ _ t) (up row.chain))
    (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep jCode)) (of_eq (formulaCode_rename _ _ _ _ u) (keep typedG))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (keep quote)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (keep query))
    (of_eq (implication_rename _ _ _ _ _ _ u) (keep atParent)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ u) (keep bottom))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (up row.schemas.bindWitness))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (up row.schemas.bindChild))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (up row.schemas.bindCondition))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ t) (up row.schemas.conjunction))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep fCode))
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ t) (up row.parameters))
    (of_eq (termList_rename _ _ _ _ _ u) (keep tuple)) prefix_
    ((map_row row t up).read_leaves relocate direct (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz)))
    (use u (t (s (base 0))) D zf₂ keep (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (up replace))
      prefix_ suffix (parent_background zf₂ (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ u) (keep arguments))
        (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (up replace))) (map_row row t up) applied)

theorem from_parent_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (direct : ForcingCollectionAssignment.DirectQuery)
    (relocate : ForcingCollectionSeeds.DirectRelocation)
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m}
    (rows : ForcingCollectionSeeds.AtParent Γ ForcingTargetTheory.constructibleNameDomain w z f j n matrix sc)
    (b old K parent params nil bare whole graph args Q G Bot : Fin m)
    (hz : Derives Γ (empty z)) (guard : ForcingFilterAssignment.ParentGuard Γ ForcingTargetTheory.constructibleNameDomain
      w z f j b old parent G) (typedG : Derives Γ (formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (arguments : Derives Γ (ForcingExistDomainImages.data 40 w f j z b old K parent whole graph args))
    (query : Derives Γ (substituted w nil args z j z b bare Q)) (tuple : Derives Γ (termList w n z b params))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ParentCase Γ w z f j n matrix b old parent params nil args G Bot sc) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Bot) := by
  have input := Derives.conjL arguments
  exact from_parent_domain hZ direct relocate rows b old K parent params nil bare whole graph args Q G Bot hz
    (guard.at_query hZ K nil bare whole graph args Q (.conjL input) hz (.conjL (.conjR (.conjR (.conjR input))))
      (.conjL (.conjR (.conjR input))) (.conjL (.conjR input)) typedG quote arguments query)
    typedG quote arguments query tuple bottom use

/-- Uniform ground replay available to the parent binder at every later context. -/
def AtParent {m} (Γ : Context m) (w z f j n matrix : Fin m) (sc : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    ∀ (b old K parent params nil bare whole graph args Q G Bot : Fin l),
    Derives Δ (empty (r z)) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G Q) →
    Derives Δ (formulaCode (r w) G (r z) b) →
    Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain)
      (r w) bare) →
    Derives Δ (ForcingExistDomainImages.data 40 (r w) (r f) (r j) (r z) b old K parent whole graph args) →
    Derives Δ (substituted (r w) nil args (r z) (r j) (r z) b bare Q) →
    Derives Δ (termList (r w) (r n) (r z) b params) → Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) Bot) →
    ParentCase Δ (r w) (r z) (r f) (r j) (r n) (r matrix) b old parent params nil args G Bot (r ∘ sc) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) b G Bot)

theorem from_reads (direct : ForcingCollectionAssignment.DirectQuery) (relocate : ForcingCollectionSeeds.DirectRelocation)
    {m} {Γ : Context m} {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m}
    (rows : ForcingCollectionSeeds.AtParent Γ ForcingTargetTheory.constructibleNameDomain w z f j n matrix sc) :
    AtParent Γ w z f j n matrix sc := by
  intro l Δ r zf move
  refine from_parent_domain zf direct relocate ?_
  intro k Ξ s zf₁ step
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename (s ∘ r)) :=
    of_eq (rename_comp F r s) (step (move h))
  exact rows (s ∘ r) zf₁ pass

end PPAC.Migration.ForcingCollectionGround
