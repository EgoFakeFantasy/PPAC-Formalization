import PPAC.Migration.CheckerDecision
import PPAC.Migration.ForcingCollectionGround

namespace PPAC.Migration.CheckerGroundInstance
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open Internal Source SourceLogic HornBinderSyntax ForcingFilterAssignment
open SyntaxRenameQuerySyntax (of_eq)

/-- Slots for one ground parameter list and for the native predicate before
the original schema compiler moves its bound variables. -/
structure Input (m : Nat) where
  w : Fin m
  z : Fin m
  b : Fin m
  count : Fin m
  predicate : Fin m
  D : Fin m
  nil : Fin m
  scopes : Fin 4 → Fin m

def Input.map {m l} (a : Input m) (r : Fin m → Fin l) : Input l :=
  ⟨r a.w,r a.z,r a.b,r a.count,r a.predicate,r a.D,r a.nil,r ∘ a.scopes⟩

def fields {m} (a : Input m) (x : Fin 6 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled a.w (x 0) (a.scopes 0) a.predicate).conj <|
  (SchemaAxiomCompilation.compiledMatrix 0 a.w a.count a.z (x 0) (x 2) a.scopes).conj <|
  (Formula.equal (x 3) (x 2)).conj <|
  (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram false) a.w (ForcingSchemaSeparation.ParentInputs (x 2) (x 3)) (x 4)).conj <|
  (SyntaxUnaryIterationSyntax.forallClosure a.w (x 4) a.count (x 1)).conj <|
  (SyntaxMixedFormulaJudgmentSyntax.substituted a.w a.D a.nil a.count a.z a.z a.b (x 4) (x 5)).conj
  (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) a.w a.z a.b (x 5))

private theorem fields_rename {m l} (a : Input m) (x : Fin 6 → Fin m) (r : Fin m → Fin l) :
    (fields a x).rename r = fields (a.map r) (r ∘ x) := by
  simp only [fields,Input.map,Formula.rename,ProjectCompilerCodeSyntax.compiled_rename,
    SchemaAxiomCompilation.compiledMatrix_rename,HornExprSyntax.graph_rename,
    SyntaxUnaryIterationSyntax.forallClosure_rename,
    SyntaxMixedFormulaJudgmentSyntax.substituted_rename,InternalProofConjunction.proved_rename,Function.comp_apply]
  rw [← ForcingSchemaSeparation.parentInputs_map (x 2) (x 3) r]
  rfl

def witnesses {m} (a : Input m) : Formula m := existsMany 6 (fields (a.map (old 6)) (slot 6))

theorem produce {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (a : Input m)
    (ow : Derives Γ (OmegaSyntax.omega a.w)) (ez : Derives Γ (OmegaSyntax.empty a.z))
    (chain : Derives Γ (SchemaIndexSyntax.chain a.count a.scopes))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode a.w a.predicate (a.scopes 0) a.z))
    (table : Derives Γ (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil)) :
    Derives Γ (witnesses a) := by
  have hn := Derives.conjL table
  have hb := Derives.conjR (Derives.conjL (Derives.conjR table))
  have checked := SchemaBodyReification.checked_schema zf false a.w a.z a.count a.predicate a.scopes ow ez hn chain typed
  refine ForcingCollectionGround.with_ground_proof zf false a.w a.z a.b a.count a.predicate a.nil a.scopes
    ow ez hb hn chain nil checked _ ?_
  intro l Δ r raw full zf₁ move comp result parent checked'
  refine ForcingFilterAssignment.with_ground_instance zf₁ (r a.w) (r a.z) (r a.b) (r a.count) raw full
    (r a.D) (r a.nil) (r ∘ a.scopes) (of_eq (OmegaSyntax.omega_rename _ r) (move ow))
    (of_eq (OmegaSyntax.empty_rename _ r) (move ez)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r)
    (move table)) result parent checked' _ ?_
  intro j Θ s zf₂ lift g
  let t := s ∘ r
  let x : Fin 6 → Fin j := HenkinAtoms.cons (s raw) (HenkinAtoms.cons (s full)
    (HenkinAtoms.cons g.matrix (HenkinAtoms.cons g.copy (HenkinAtoms.cons g.core (HenkinAtoms.cons g.query Fin.elim0)))))
  have fr : Derives Θ (fields (a.map t) x) := .conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s)
    (lift comp)) (.conjI g.matrixRow (.conjI g.sameMatrix (.conjI g.template (.conjI g.closure (.conjI g.atParameters g.proof)))))
  rw [SourceAlgebra.rename_comp]
  simp only [witnesses,existsMany_rename,fields_rename]
  apply HornBinderRules.intro_many 6 _ x
  rw [fields_rename]
  simpa only [Input.map,Function.comp_def,assign_old,assign_slot,lift_old,lift_slot,t] using fr

open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ}
local notation "V" => Project.FirstOrderSemantics.reduct M

/-- Witnesses from the original checker for any internally typed matrix,
with the same numerical term list and a retained compiler equation. -/
theorem read (hM : FirstOrder.Theory.Models M nativeZF) {m} (v : Fin m → (V).Domain) (a : Input m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v a.w)) (ez : ∀ y, ¬ (V).mem y (v a.z))
    (chain : Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (typed : HenkinRebase.Typed (M := M) (v a.w) (v (a.scopes 0)) (v a.z) (v a.predicate))
    (table : Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D))
    (nil : Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil)) :
    ∃ e : Fin (m+6) → (V).Domain, (∀ i, e (old 6 i) = v i) ∧ Formula.Realize (V).mem e (fields (a.map (old 6)) (slot 6)) := by
  apply CheckerAtomReading.unpack 6
  have zero : Formula.Realize (V).mem v (OmegaSyntax.empty a.z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using ez
  exact SourceInterpretation.read v (produce (SourceInterpretation.zf hM v) a
    (.hyp ((ConstructibleParameters.omega_at _ v a.w).mpr ow)) (.hyp zero) (.hyp chain)
    (.hyp ((HenkinRebase.typed_at v a.w (a.scopes 0) a.z a.predicate).mpr typed)) (.hyp table) (.hyp nil))

def instanceOf {m} {a : Input m} {x : Fin 6 → Fin m} {v : Fin m → (V).Domain}
    (h : Formula.Realize (V).mem v (fields a x)) :
    GroundInstance (SourceInterpretation.valuation (V).mem v) a.w a.z a.b a.count (x 0) (x 1) a.D a.nil a.scopes :=
  ⟨x 2,x 3,x 4,x 5,.hyp h.2.1,.hyp h.2.2.1,.hyp h.2.2.2.1,.hyp h.2.2.2.2.1,.hyp h.2.2.2.2.2.1,.hyp h.2.2.2.2.2.2⟩

/-- Apply the original Collection proof to the supplied domain term. Keep
both placements of the same original predicate and their actual queries. -/
def collectionFields {m} (a : Input m) (term : Fin m) (x : Fin 12 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled a.w (x 0) (a.scopes 1) a.predicate).conj <|
  (SchemaAxiomCompilation.compiledMatrix 1 a.w a.count a.z (x 0) (x 1) a.scopes).conj <|
  (SchemaAxiomCompilation.compiledMatrix 2 a.w a.count a.z (x 0) (x 2) a.scopes).conj <|
  (OmegaSyntax.successor (x 3) a.count).conj <| (StructuralListSyntax.consCode a.w term a.D (x 4)).conj <|
  (ForcingCollectionAntecedent.children a.w (x 1) (x 2) (x 5) (x 6) (x 7) (x 8)).conj <|
  (SyntaxMixedFormulaJudgmentSyntax.substituted a.w (x 4) a.nil (x 3) a.z a.z a.b (x 5) (x 9)).conj <|
  (ForcingFormulaDiagram.binaryData 2 a.w (x 4) a.nil (x 3) a.z a.z a.b (x 6) (x 7) (x 9) (x 10) (x 11)).conj
    (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) a.w a.z a.b (x 9))

private theorem collection_map {m l} (a : Input m) (term : Fin m) (x : Fin 12 → Fin m) (r : Fin m → Fin l) :
    (collectionFields a term x).rename r = collectionFields (a.map r) (r term) (r ∘ x) := by
  simp only [collectionFields,Input.map,Source.Formula.rename,ProjectCompilerCodeSyntax.compiled_rename,
    SchemaAxiomCompilation.compiledMatrix_rename,OmegaSyntax.successor_rename,StructuralListSyntax.consCode_rename,
    ForcingCollectionAntecedent.children_rename,SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
    ForcingFormulaDiagram.binaryData_rename,InternalProofConjunction.proved_rename,Function.comp_def]

private def collected {m} (a : Input m) (term : Fin m) : Formula m :=
  existsMany 12 (collectionFields (a.map (old 12)) (old 12 term) (slot 12))

private theorem collect {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (a : Input m) (term : Fin m)
    (ow : Derives Γ (OmegaSyntax.omega a.w)) (ez : Derives Γ (OmegaSyntax.empty a.z))
    (chain : Derives Γ (SchemaIndexSyntax.chain a.count a.scopes))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode a.w a.predicate (a.scopes 1) a.z))
    (table : Derives Γ (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil))
    (domain : Derives Γ (SyntaxTermSyntax.term a.w a.z a.b term)) : Derives Γ (collected a term) := by
  have nw := Derives.conjL table
  have bw := Derives.conjR (Derives.conjL (Derives.conjR table))
  have schema := SchemaBodyReification.checked_schema zf true a.w a.z a.count a.predicate a.scopes ow ez nw chain typed
  refine ForcingCollectionGround.with_ground_proof zf true a.w a.z a.b a.count a.predicate a.nil a.scopes
    ow ez bw nw chain nil schema _ ?_
  intro l Δ r raw full zf₁ move comp result parent proof
  have omega := of_eq (OmegaSyntax.omega_rename _ r) (move ow)
  have zero := of_eq (OmegaSyntax.empty_rename _ r) (move ez)
  refine ForcingCollectionGround.with_collection_instance zf₁ (r a.w) (r a.z) (r a.b) (r a.count) raw full
    (r a.D) (r a.nil) (r ∘ a.scopes) omega zero (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r)
      (move table)) result parent proof _ ?_
  intro k Ξ s zf₂ lift instance_
  let t := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) := of_eq (SourceAlgebra.rename_comp F r s) (lift (move h))
  refine instance_.at_domain zf₂ (t term) (of_eq (OmegaSyntax.omega_rename _ t) (carry ow))
    (of_eq (OmegaSyntax.empty_rename _ t) (carry ez)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (carry domain)) _ ?_
  intro j Θ u zf₃ step d
  let e := u ∘ t
  let x : Fin 12 → Fin j := HenkinAtoms.cons (u (s raw)) <| HenkinAtoms.cons (u instance_.first) <| HenkinAtoms.cons (u instance_.second) <|
    HenkinAtoms.cons d.next <| HenkinAtoms.cons d.table <| HenkinAtoms.cons d.body <| HenkinAtoms.cons d.left <| HenkinAtoms.cons d.right <|
    HenkinAtoms.cons d.inner <| HenkinAtoms.cons d.query <| HenkinAtoms.cons d.totality <| HenkinAtoms.cons d.family Fin.elim0
  have origin := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ (u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s u) (step (lift comp)))
  have row : Derives Θ (collectionFields (a.map e) (e term) x) := .conjI origin <|
    .conjI (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ u) (step instance_.firstRow)) <|
    .conjI (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ u) (step instance_.secondRow)) <|
    .conjI d.successor (.conjI d.assignment (.conjI d.source (.conjI d.parent (.conjI d.atChildren d.proof))))
  simp only [collected,existsMany_rename,collection_map]
  apply HornBinderRules.intro_many 12 _ x
  rw [collection_map]
  simpa only [Input.map,Function.comp_def,assign_old,assign_slot,lift_old,lift_slot,e,t] using row

theorem read_collection (hM : FirstOrder.Theory.Models M nativeZF) {m} (v : Fin m → (V).Domain)
    (a : Input m) (term : Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v a.w)) (ez : ∀ x, ¬ (V).mem x (v a.z))
    (chain : Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (typed : HenkinRebase.Typed (M := M) (v a.w) (v (a.scopes 1)) (v a.z) (v a.predicate))
    (table : Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D))
    (nil : Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil))
    (domain : Formula.Realize (V).mem v (SyntaxTermSyntax.term a.w a.z a.b term)) :
    ∃ e : Fin (m+12) → (V).Domain, (∀ i, e (old 12 i) = v i) ∧
      Formula.Realize (V).mem e (collectionFields (a.map (old 12)) (old 12 term) (slot 12)) := by
  apply CheckerAtomReading.unpack 12
  have zero : Formula.Realize (V).mem v (OmegaSyntax.empty a.z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using ez
  exact SourceInterpretation.read v (collect (SourceInterpretation.zf hM v) a term
    (.hyp ((ConstructibleParameters.omega_at _ v a.w).mpr ow)) (.hyp zero) (.hyp chain)
    (.hyp ((HenkinRebase.typed_at v a.w (a.scopes 1) a.z a.predicate).mpr typed)) (.hyp table) (.hyp nil) (.hyp domain))

end PPAC.Migration.CheckerGroundInstance
