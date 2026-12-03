import PPAC.Migration.ForcingCollectionSeeds
import PPAC.Migration.ForcingPPLeaf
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
  move_facts move with [hw => hw₁, hz => hz₁ : empty_rename]
  have result := Derives.conjL (.conjR data)
  have typed := SchemaShellTyping.result_type zf collection _ _ _ _ _ (r ∘ scopes) hw₁ (move hc) hz₁
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain)) result
  have atScope : Derives Δ ((InternalProofConjunction.proved (OriginalAxiomCodeTest.test false)
      (r w) (r z) (r b) (v 1)).conj
      (substituted (r w) (r nil) (r nil) (r z) (r z) (r z) (r b) (v 1) (v 1))) := by
    refine with_closed_scope_substitution zf (r w) (r z) (r b) (v 1) hw₁ hz₁ (move hb) typed _ ?_
    intro k Ξ s M L index zf₁ lift encoded conversion executed
    simp only [Formula.rename, InternalProofConjunction.proved_rename, substituted_rename]
    move_facts lift with [hw₁ => hw₂, hz₁ => hz₂ : empty_rename]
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
  move_facts move with [hw => hw₁, inputs => inputs₁ : HornExprSyntax.environmentNat_rename]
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

attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct

open InternalProofBackground (implication implication_rename)


open YesMetaZFC.SetTheory (SetSort)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context)

private def openedBoundMatrix (body : Formula 42) : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match quotedMatrix body with
  | .existsE .set body => body
  | _ => .falsum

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

private def boundSide (body : Formula 42) (right : Bool) : PureSyntaxQuotation.Fm [SetSort.set, SetSort.set] (fo_bound_context 41) :=
  match openedBoundMatrix body with
  | .conj name edges => if right then edges else name
  | _ => .falsum

def orbitSide := boundSide ForcingCollectionFamilyBound.nameFamilyBody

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

abbrev OrbitCover {m} (Γ : Context m) (w z j b a T S G : Fin m) :=
  IndexQuery Γ (orbitSide true) w z j b a T S G

def OrbitProperties.cover {m} {Γ : Context m} {w z j b a T S Q G : Fin m}
    (h : OrbitProperties Γ w z j b a T S Q G) : OrbitCover Γ w z j b a T S G :=
  ⟨h.edgesRaw, h.edges, h.edgesQuote, .conjR (.conjR h.parts), h.covers⟩

/-- The forty background entries common to the seed and orbit, together
    with the two occurrences of the condition carrier in the seed table. -/
structure OrbitBackground {m} (Γ : Context m) (w z f j K b S : Fin m) where
  base : Fin m
  typed : Derives Γ (termList w f z b base)
  carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K base)
  fields : ∀ u : Fin 40, Derives Γ (ForcingAtomicMonoImages.route u.val u.val w base S)
  sigma : Derives Γ (ForcingAtomicMonoImages.route 41 40 w base S)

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

def entryDensity := quotedMatrix ForcingCollectionEntry.denseIndexAtProduct
def entryAtName := allBody entryDensity
def entryAtCondition := allBody entryAtName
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

private def entryFactsAtTerms := exBody (exBody (exBody (exBody (exBody entryWitnesses))))

abbrev separationCover := quotedMatrix (ForcingSeparationConstructible.coversEntries 40 33 41)
abbrev separationParent := quotedMatrix ForcingSeparationConstructible.productParent
abbrev separationCoverWithParent : PureSyntaxQuotation.Fm [.set] (fo_bound_context 41) :=
  .conj separationCover separationParent

def initialFreeSlot : Fin 42 → Fin 41 :=
  Fin.lastCases (Fin.last 40) (Fin.lastCases (33 : Fin 41) (fun i => i.castSucc))

def ProductBackground {m} (Γ : Context m) (w free args : Fin m) : Prop :=
  ∀ i : Fin 40, Derives Γ (ForcingAtomicMonoImages.route i.val i.val w free args)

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

theorem ProductBackground.select {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z f j b base p S args : Fin m}
    (fields : ProductBackground Γ w base args) (hw : Derives Γ (omega w))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p S)) : ProductBackground Γ w S args :=
  fun i => ForcingAtomicMonoImages.route_compose zf hw (route_before_condition zf i.castSucc hj hf replace) (fields i)

/-- Keep the actual five openings of the product-density conclusion. Each new
table extends the renamed table of the preceding witness. -/
structure EntryWitnesses {m} (Γ : Context m) (w z j b a T S raw result G : Fin m) where
  condition : QuotedWitness (exBody entryWitnesses) Γ w z j b a T S raw result G
  child : QuotedWitness (exBody (exBody entryWitnesses)) Γ w z j condition.scope condition.next (condition.outputs 7) (condition.images 9) condition.matrix (condition.outputs 8) condition.guard.localGuard
  label : QuotedWitness (exBody (exBody (exBody entryWitnesses))) Γ w z j child.scope child.next (child.outputs 7) (child.images 9) child.matrix (child.outputs 8) child.guard.localGuard
  edge : QuotedWitness (exBody (exBody (exBody (exBody entryWitnesses)))) Γ w z j label.scope label.next (label.outputs 7) (label.images 9) label.matrix (label.outputs 8) label.guard.localGuard
  index : QuotedWitness (entryFactsAtTerms) Γ w z j edge.scope edge.next (edge.outputs 7) (edge.images 9) edge.matrix (edge.outputs 8) edge.guard.localGuard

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
  move_facts move with [cons => cons1, ht => hHead1 : SyntaxTermSyntax.term_rename]
  have suffixEq := ForcingWeakenedImages.bound_tail_agrees hZ2 (e w) (e a) (e A) (e f) (e z) (e b) (e d)
    (e T) (e S) (e Prefix) (e S) (e head) (s H) (s Tail) cols (e ∘ v)
    (of_eq (successor_rename _ _ e) (carry hA)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hh))
    hHead1 (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move hList))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hc)) cons1 hSuffix
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v e) (carry hv))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use e (s H) cols hZ2 carry rfl rfl rfl
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (move hRen)) hHead1
    (StructuralListCodeFields.tail_subst (e w) (s H) (s Tail) (cols 8) (e (v 8)) (eq_symm suffixEq) cons1) hSuffix)

end PPAC.Migration.ForcingCollectionGround
