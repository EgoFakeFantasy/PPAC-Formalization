import PPAC.Migration.ForcingSeparationChallenge

/-! The universal biconditional of the original Separation instance, read from
its actual forcing compiler row, with both operands in the extended scope. -/
namespace PPAC.Migration.ForcingSeparationPoint
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
private abbrev SchemaOrder := ForcingTargetTheory.constructibleOrder
private abbrev SchemaDomain := ForcingTargetTheory.constructibleNameDomain
attribute [local irreducible] ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
set_option maxRecDepth 32768

/-- The right side of the source biconditional is membership in the original
name conjoined with the original matrix in this same scope. -/
def rightParts {m} (w z f j B C matrix Y : Fin m) : Formula m :=
  existsMany 2 ((ForcingCollectionFamilyCompiler.memberProgram SchemaOrder (old 2 w) (old 2 z) (old 2 B) (slot 2 0) 2).conj
    ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain (old 2 w) (old 2 z) (old 2 f) (old 2 j)
      (old 2 B) (old 2 matrix) (slot 2 1)).conj
      (ForcingLogicalCode.binary 0 SchemaOrder (old 2 w) (old 2 B) (old 2 C) (old 2 f) (old 2 j) (slot 2 0) (slot 2 1) (old 2 Y))))

theorem rightParts_rename {m l} (w z f j B C matrix Y : Fin m) (r : Fin m → Fin l) :
    (rightParts w z f j B C matrix Y).rename r = rightParts (r w) (r z) (r f) (r j) (r B) (r C) (r matrix) (r Y) := by
  simp only [rightParts, existsMany_rename, Formula.rename, ForcingCollectionFamilyCompiler.memberProgram_rename,
    ForcingCodeRecursion.compiled_rename, ForcingLogicalCode.binary_rename, lift_old, lift_slot]

private theorem right_at_source {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j B C D E raw Y two : Fin m} (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w env)) (sc : Derives Γ (successor C B))
    (sd : Derives Γ (successor D C)) (se : Derives Γ (successor E D))
    (origin : Derives Γ (HornExprSyntax.graph (ForcingCollectionPoint.rightOf ForcingFilterAssignment.pointEquation) w env raw))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode w raw B z))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B raw Y)) :
    Derives Γ (rightParts w z f j B C (env 0) Y) := by
  let memExpr := ForcingCollectionPoint.boundMember 2
  let nodes : Fin 2 → YesMetaZFC.Automation.ObjectHorn.Expr 3 := Fin.cases memExpr (fun _ => .var 0)
  let out := rightParts w z f j B C (env 0) Y
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (HornExprSyntax.graph memExpr (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf memExpr w env hw inputs) out ?_
  intro l Δ r v zf₁ move atom
  have wt := of_eq (omega_rename _ r) (move hw)
  have hn := of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (move inputs)
  let vals := SyntaxAtomSyntax.two (v 0) (r (env 0))
  have nodesAt : ∀ i, Derives Δ (HornExprSyntax.graph (nodes i) (r w) (r ∘ env) (vals i)) := by
    intro i
    exact Fin.cases (.conjR atom) (fun j => Fin.cases (.conjI (.conjL hn) (.eqRefl _)) (fun x => Fin.elim0 x) j) i
  have rawHead : Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (v 0) (r (env 0)) (r raw)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₁ 2 5 nodes (r w) (r raw) (r ∘ env) vals wt hn nodesAt))
      (of_eq (HornExprSyntax.graph_rename _ _ _ _ r) (move origin))
  have rawType := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)
  have atomType := Derives.conjL (.conjR (.impE (.conjL (FormulaCodeKnownLogical.binary0_iff zf₁ _ _ _ _ _ _ wt rawHead)) rawType))
  have bound := SyntaxNodeInjective.constructor_range zf₁ 2 5 (r w) vals (r raw) wt rawHead
  refine ForcingCodeBinary.with_compiled_childrenFor (ForcingAtomCode.originalTemplates SchemaOrder) zf₁ 0 SchemaOrder SchemaDomain
    _ _ _ _ _ _ _ _ _ _ _ _ wt (NaturalOrderBasic.ordinal zf₁ _ _ wt bound)
    (of_eq (successor_rename _ _ r) (move sc)) (of_eq (successor_rename _ _ r) (move sd))
    (of_eq (successor_rename _ _ r) (move se)) rawHead
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move compiled)) (out.rename r) ?_
  intro n Θ s oldMember matrixResult zf₂ lift _ readMember readMatrix connective
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have member := ForcingCollectionFamilyCompiler.member_program_from_graph (index := 2) zf₂ SchemaOrder SchemaDomain
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h2)) (of_eq (HornExprSyntax.environmentNat_rename _ _ _ e) (pass inputs))
    (of_eq (HornExprSyntax.graph_rename _ _ _ _ s) (lift (.conjR atom)))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (lift atomType))
    (of_eq (successor_rename _ _ e) (pass sc)) (of_eq (successor_rename _ _ e) (pass sd))
    (of_eq (successor_rename _ _ e) (pass se)) readMember
  apply of_eq (rename_comp out r s).symm
  rw [show out = rightParts w z f j B C (env 0) Y from rfl, rightParts_rename]
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two oldMember matrixResult)
  simp only [Formula.rename, ForcingCollectionFamilyCompiler.memberProgram_rename, ForcingCodeRecursion.compiled_rename,
    ForcingLogicalCode.binary_rename, assign_old, assign_slot]
  exact .conjI member (.conjI readMatrix connective)

def fields {m} (w z f j A B C equation forced : Fin m) (env : Fin 3 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  let point := ForcingFilterAssignment.pointEquation
  (successor (v 0) C).conj ((HornExprSyntax.graph point w env (v 1)).conj
    ((SyntaxLogicalSyntax.singleCode 9 w (v 1) equation).conj
      ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 1) (v 2)).conj
        ((ForcingLogicalCode.universal SchemaOrder SchemaDomain w A B C (v 0) f j (v 2) forced).conj
          ((HornExprSyntax.graph (ForcingCollectionPoint.leftOf point) w env (v 3)).conj
            ((HornExprSyntax.graph (ForcingCollectionPoint.rightOf point) w env (v 5)).conj
              ((SyntaxLogicalSyntax.binaryCode 3 w (v 3) (v 5) (v 1)).conj
                ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 3) (v 4)).conj
                  ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 5) (v 6)).conj
                    ((ForcingLogicalCode.binary 3 SchemaOrder w B C f j (v 4) (v 6) (v 2)).conj
                      ((ForcingCollectionFamilyCompiler.memberProgram SchemaOrder w z B (v 4) 1).conj
                        (rightParts w z f j B C (env 0) (v 6)))))))))))))

theorem fields_rename {m l} (w z f j A B C equation forced : Fin m)
    (env : Fin 3 → Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (fields w z f j A B C equation forced env v).rename r =
      fields (r w) (r z) (r f) (r j) (r A) (r B) (r C) (r equation) (r forced) (r ∘ env) (r ∘ v) := by
  simp only [fields, Formula.rename, successor_rename, HornExprSyntax.graph_rename,
    SyntaxLogicalSyntax.singleCode_rename, SyntaxLogicalSyntax.binaryCode_rename, ForcingCodeRecursion.compiled_rename,
    ForcingLogicalCode.universal_rename, ForcingLogicalCode.binary_rename, ForcingCollectionFamilyCompiler.memberProgram_rename, rightParts_rename, Function.comp_apply] <;> rfl

def row {m} (w z f j A B C equation forced : Fin m) (env : Fin 3 → Fin m) : Formula m :=
  existsMany 7 (fields (old 7 w) (old 7 z) (old 7 f) (old 7 j) (old 7 A) (old 7 B) (old 7 C)
    (old 7 equation) (old 7 forced) (old 7 ∘ env) (slot 7))

theorem row_rename {m l} (w z f j A B C equation forced : Fin m)
    (env : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (row w z f j A B C equation forced env).rename r =
      row (r w) (r z) (r f) (r j) (r A) (r B) (r C) (r equation) (r forced) (r ∘ env) := by
  have envAt : HornBinderSyntax.lift 7 r ∘ (old 7 ∘ env) = old 7 ∘ (r ∘ env) := funext (fun i => lift_old 7 r (env i))
  have slots : HornBinderSyntax.lift 7 r ∘ slot 7 = slot 7 := funext (lift_slot 7 r)
  simp only [row, existsMany_rename, fields_rename, lift_old, envAt, slots]

private theorem checked_source_type {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j n Q a A B C : Fin m} (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j a n Q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w n a z) := by
  let atoms := ForcingAtomCode.originalTemplates SchemaOrder
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let g := Fin.last m
  let G := ForcingCodeRecursion.graphFor atoms SchemaOrder SchemaDomain (r w) (r z) (r f) (r j) g (r n)
  let Δ := Context.add G (Context.image Formula.raise Γ)
  apply Derives.exE (p := G) (ForcingCodeRecursion.exists_graphFor atoms zf SchemaOrder SchemaDomain w z f j n hn)
  have move {F : Formula m} (pr : Derives Γ F) : Derives Δ (F.rename r) := under pr G
  have step := ForcingCodeUnique.compiled_stepFor atoms (ZFContext.under zf G) SchemaOrder SchemaDomain
    (r w) (r z) (r f) (r j) (r n) g (r a) (r A) (r B) (r C) (r Q) (of_eq (omega_rename _ r) (move hw))
    (of_eq (OrdinalSyntax.ordinal_rename _ r) (move hn)) (of_eq (successor_rename _ _ r) (move hA))
    (of_eq (successor_rename _ _ r) (move hB)) (of_eq (successor_rename _ _ r) (move hC))
    (show Derives Δ G from .hyp (Or.inl rfl)) (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move compiled))
  exact of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r).symm (.conjL step)

theorem from_equation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j A B C matrix copy equation forced : Fin m}
    (hw : Derives Γ (omega w)) (hC : Derives Γ (.mem C w))
    (succB : Derives Γ (successor B A)) (succC : Derives Γ (successor C B))
    {one two : Fin m} (hz : Derives Γ (empty z)) (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hTwo : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph ForcingFilterAssignment.filteredEquation w
      (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j A equation forced)) :
    Derives Γ (row w z f j A B C equation forced (ForcingSchemaSeparation.ParentInputs matrix copy)) := by
  let env := ForcingSchemaSeparation.ParentInputs matrix copy
  let out := row w z f j A B C equation forced env
  refine ForcingCollectionFamilyCompiler.with_universal_binary zf 3 ForcingFilterAssignment.pointEquation rfl
    SchemaOrder SchemaDomain env hw inputs succB succC hC graph compiled out ?_
  intro l Δ r D E raw left right value X Y zf₁ move next final atRaw atLeft atRight binder iffCode allCode compiledRaw compiledLeft compiledRight iffOut
  have wt := of_eq (omega_rename _ r) (move hw)
  have pointNat := SyntaxNodeInjective.constructor_range zf₁ 2 8 (r w) (SyntaxAtomSyntax.two left right) raw wt iffCode
  have sc := of_eq (successor_rename _ _ r) (move succC)
  have checked := checked_source_type zf₁ wt (NaturalOrderBasic.ordinal zf₁ _ _ wt pointNat) sc next final compiledRaw
  have children := Derives.impE (.conjL (FormulaCodeKnownLogical.binary3_iff zf₁ _ _ _ _ _ _ wt iffCode)) checked
  have member := ForcingCollectionFamilyCompiler.member_program_from_graph (index := 1) zf₁ SchemaOrder SchemaDomain wt
    (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hOne))
    (of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (move inputs)) atLeft (.conjL (.conjR children)) sc next final compiledLeft
  have rhs := right_at_source zf₁ (r ∘ env) wt (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hTwo)) (of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (move inputs))
    sc next final atRight (.conjR (.conjR children)) compiledRight
  let vals : Fin 7 → Fin l := Fin.cases D (Fin.cases raw (Fin.cases value (Fin.cases left (Fin.cases X (SyntaxAtomSyntax.two right Y)))))
  change Derives Δ ((row w z f j A B C equation forced env).rename r)
  rw [row_rename]
  apply HornBinderRules.intro_many 7 _ vals
  have envAt : HornBinderSyntax.assign 7 vals ∘ (old 7 ∘ (r ∘ env)) = r ∘ env := funext (fun i => assign_old 7 vals (r (env i)))
  have slots : HornBinderSyntax.assign 7 vals ∘ slot 7 = vals := funext (assign_slot 7 vals)
  rw [fields_rename]
  simp only [assign_old, envAt, slots, fields]
  exact .conjI next (.conjI atRaw (.conjI binder (.conjI compiledRaw (.conjI allCode
    (.conjI atLeft (.conjI atRight (.conjI iffCode (.conjI compiledLeft (.conjI compiledRight (.conjI iffOut (.conjI member rhs)))))))))))

def ConjunctionRoots {m} (Γ : Context m) (w z b G Q X Y : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
    let root := fun target => Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
      (r w) (r z) (r b) (r G) target)
    root (r Q) ↔ root (r X) ∧ root (r Y)

/-- Read the conjunction at the challenged assignment. All three roots below
use the same condition, guard and name tuple, including at nonstandard arity. -/
theorem with_right_query {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j B C matrix right names free b Q G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (parts : Derives Γ (rightParts w z f j B C matrix right))
    (atRight : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w names free B f z b right Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (atom body atAtom atBody : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (ForcingCollectionFamilyCompiler.memberProgram SchemaOrder (r w) (r z) (r B) atom 2) →
      Derives Δ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain (r w) (r z) (r f) (r j) (r B) (r matrix) body) →
      Derives Δ (ForcingFormulaDiagram.binaryData 0 (r w) (r names) (r free) (r B) (r f) (r z) (r b) atom body (r Q) atAtom atBody) →
      ConjunctionRoots Δ (r w) (r z) (r b) (r G) (r Q) atAtom atBody → Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  refine NativeProofQuotation.eliminate_objects zf 2 (fun r v =>
    (ForcingCollectionFamilyCompiler.memberProgram SchemaOrder (r w) (r z) (r B) (v 0) 2).conj
    ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain (r w) (r z) (r f) (r j) (r B) (r matrix) (v 1)).conj
      (ForcingLogicalCode.binary 0 SchemaOrder (r w) (r B) (r C) (r f) (r j) (v 0) (v 1) (r right)))) parts out ?_
  intro l Δ r v zf₁ move operands
  have element := Derives.conjL operands
  have term := Derives.conjL (.conjR operands)
  have and_ := Derives.conjL (.conjR (.conjR operands))
  have query := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move atRight)
  refine NativeProofQuotation.eliminate_objects zf₁ 2 (fun s a => ForcingFormulaDiagram.binaryData 0 (s (r w))
    (s (r names)) (s (r free)) (s (r B)) (s (r f)) (s (r z)) (s (r b)) (s (v 0)) (s (v 1)) (s (r Q)) (a 0) (a 1))
    (ForcingFormulaDiagram.binary_output zf₁ 0 _ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw)) and_ query)
    (out.rename r) ?_
  intro n Θ s a zf₂ up actual
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (up (move pr))
  apply of_eq (rename_comp out r s).symm
  apply use e (s (v 0)) (s (v 1)) (a 0) (a 1) zf₂ pass
    (of_eq (ForcingCollectionFamilyCompiler.memberProgram_rename _ _ _ _ _ s) (up element))
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ s) (up term)) actual
  intro k Λ t zf₃ extend
  let g := t ∘ e
  have through {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (extend (pass pr))
  have om := of_eq (omega_rename _ g) (through hw)
  have zero := of_eq (empty_rename _ g) (through hz)
  have ty := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ g) (through guard)
  have tQ := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ g) (through (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atRight))
  have data_ := of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ t) (extend actual)
  have tA := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR data_))
  have tB := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR data_))
  constructor
  · intro positive
    refine ⟨ForcingRelationGuardProof.chain zf₃ test _ _ _ _ _ _ om zero ty tQ tA positive ?_,
      ForcingRelationGuardProof.chain zf₃ test _ _ _ _ _ _ om zero ty tQ tB positive ?_⟩
    · exact ForcingRelationGuardProof.project zf₃ test false _ _ _ _ _ _ om zero tA tB tQ (.conjL data_)
    · exact ForcingRelationGuardProof.project zf₃ test true _ _ _ _ _ _ om zero tA tB tQ (.conjL data_)
  · rintro ⟨member, predicate⟩
    exact ForcingProofContext.join zf₃ test _ _ _ _ _ _ _ om zero ty tA tB (.conjL data_) member predicate

/-- The actual two membership clauses and the arbitrary matrix at one
challenged name. The two substitutions of bound slot zero denote the same
term even though they come from independently compiled membership programs. -/
structure Queries {m} (Γ : Context m) (w z f j a b matrix right names free nil G QL QR : Fin m) where
  atom : Fin m
  body : Fin m
  atAtom : Fin m
  atBody : Fin m
  filtered : ForcingSeparationMember.Read Γ SchemaOrder 1 w z b names free nil G QL
  source : ForcingSeparationMember.Read Γ SchemaOrder 2 w z b names free nil G atAtom
  sameName : Derives Γ (.equal filtered.element source.element)
  compiled : Derives Γ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j a matrix body)
  rhs : Derives Γ (ForcingFormulaDiagram.binaryData 0 w names free a f z b atom body QR atAtom atBody)
  roots : ConjunctionRoots Γ w z b G QR atAtom atBody

private abbrev root {m} (Γ : Context m) (w z b G X : Fin m) :=
  Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G X)

def Queries.map {m l} {Γ : Context m} {Δ : Context l} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    Queries Δ (r w) (r z) (r f) (r j) (r a) (r b) (r matrix) (r right) (r names) (r free) (r nil)
      (r G) (r QL) (r QR) :=
  ⟨r q.atom, r q.body, r q.atAtom, r q.atBody, q.filtered.map r move, q.source.map r move, move q.sameName,
    of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move q.compiled),
    of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move q.rhs),
    fun {n} {Θ} s zf lift => q.roots (s ∘ r) zf (fun pr => of_eq (SourceAlgebra.rename_comp _ r s) (lift (move pr)))⟩

/-- The actual witness at the present condition and the original
universal density clause at every stronger condition, on the same table. -/
structure MemberWitness {m} (Γ : Context m) (w z width b nil images G : Fin m) where
  current : ForcingCollectionGround.IndexQuery Γ (ForcingSeparationMember.witnessQuote SchemaOrder)
    w z width b z nil images G
  carrier : ForcingCollectionGround.IndexQuery Γ (ForcingSeparationMember.carrierQuote 40)
    w z width b z nil images G
  stronger : ForcingCollectionGround.IndexQuery Γ
    (ForcingSeparationMember.strongerQuote SchemaOrder) w z width b z nil images G

def Queries.memberWitness {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (back : Bool) :=
  MemberWitness Γ w z (if back then q.source.width else q.filtered.width) b nil
    (if back then q.source.images else q.filtered.images) G

private theorem with_read_witness {m index} {Γ : Context m} {w z width b names free nil G F : Fin m}
    (c : ForcingSeparationMember.Read Γ SchemaOrder index w z b names free nil G F) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (size : Derives Γ (SyntaxNumeralSyntax.numeral 42 width))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pre : ForcingCollectionGround.IndexQuery Γ (ForcingRelationSource.source (ForcingPreorderCode.source SchemaOrder))
      w z width b z nil free G) (member : root Γ w z b G c.result) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      MemberWitness Δ (r w) (r z) (r c.width) (r b) (r nil) (r c.images) (r G) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine c.with_witness_from_preorder zf hw hz size gt pre member out ?_
  intro l Δ r zf₁ move current
  let active := c.map r move
  let original : ForcingCollectionGround.IndexQuery Δ (.conj
      (ForcingCollectionGround.andSide (ForcingSeparationMember.clauseQuote SchemaOrder) false)
      (ForcingCollectionGround.andSide (ForcingSeparationMember.clauseQuote SchemaOrder) true))
      (r w) (r z) (r c.width) (r b) (r z) (r nil) (r c.images) (r G) :=
    ⟨active.raw, active.result, active.quoted, active.query,
      of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r) (move member)⟩
  refine original.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move gt)) (out.rename r) ?_
  intro k Θ s zf₂ lift carrier stronger
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) zf₂ (fun pr => of_eq (rename_comp _ r s) (lift (move pr)))
    ⟨current.map s lift, carrier, stronger⟩)

theorem Queries.with_member_witness {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (back : Bool) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (size : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pre : ForcingCollectionGround.IndexQuery Γ (ForcingRelationSource.source (ForcingPreorderCode.source SchemaOrder))
      w z f b z nil free G) (source : root Γ w z b G (if back then QR else QL)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      ∀ move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r),
      (q.map r move).memberWitness back → Derives Δ (out.rename r)) : Derives Γ out := by
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (Reverse.source_rename_id J).symm pr
  cases back with
  | false =>
    exact with_read_witness q.filtered zf hw hz size gt pre ((q.filtered.law id zf pass).mp source)
      out (fun r zf₁ move entry => use r zf₁ move entry)
  | true =>
    have both := (q.roots id zf pass).mp source
    exact with_read_witness q.source zf hw hz size gt pre ((q.source.law id zf pass).mp both.1)
      out (fun r zf₁ move entry => use r zf₁ move entry)


/-- The actual matrix queries before and after changing just the condition slot. -/
structure BodyAtStrengthening {m} (Γ : Context m) (w z f j b a names free code stronger : Fin m) where
  prior : Fin m
  column : Fin m
  result : Fin m
  priorTerm : Derives Γ (SyntaxTermSyntax.term w z b prior)
  priorAt : Derives Γ (StructuralListFieldSyntax.field w free j prior)
  priorColumn : Derives Γ (ForcingReflexiveImages.replacement w f z b free j prior free)
  nextColumn : Derives Γ (ForcingReflexiveImages.replacement w f z b free j stronger column)
  query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w names column a f z b code result)

def BodyAtStrengthening.map {m l} {Γ : Context m} {Δ : Context l}
    {w z f j b a names free code stronger : Fin m} (body : BodyAtStrengthening Γ w z f j b a names free code stronger)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    BodyAtStrengthening Δ (r w) (r z) (r f) (r j) (r b) (r a) (r names) (r free) (r code) (r stronger) :=
  ⟨r body.prior, r body.column, r body.result,
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move body.priorTerm),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move body.priorAt),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move body.priorColumn),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move body.nextColumn),
    of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move body.query)⟩

private theorem with_body_at_strengthening {m} {Γ : Context m}
    {w z f j b a names free code G stronger : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (newTerm : Derives Γ (SyntaxTermSyntax.term w z b stronger))
    (old : ForcingSeparationMember.PositiveSubstitution Γ w z f b a names free code G)
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      BodyAtStrengthening Δ (r w) (r z) (r f) (r j) (r b) (r a) (r names) (r free)
        (r code) (r stronger) → Derives Δ (out.rename r)) : Derives Γ out := by
  have input := SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ hw old.query
  have namesList := Derives.conjL (.conjR input)
  have freeList := Derives.conjR (.conjR input)
  have codeType := Derives.conjL input
  have inside := SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf
  refine ForcingCollectionGround.with_typed_table_field zf hw freeList inside out ?_
  intro l Δ r prior zf₁ move atPrior priorType
  have wt := of_eq (omega_rename _ r) (move hw)
  have oldList := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move freeList)
  have self := ForcingReflexiveImages.replacement_at_current_field zf₁ _ _ _ _ _ _ _ wt
    (move (SyntaxNumerals.range zf 41 _ _ hw hj)) (move inside) oldList atPrior
  have next := ForcingReflexiveImages.exists_replacement zf₁ (r w) (r f) (r z) (r b) (r free) (r j) (r stronger) wt oldList
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move newTerm))
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s v => ForcingReflexiveImages.replacement (s (r w)) (s (r f)) (s (r z))
    (s (r b)) (s (r free)) (s (r j)) (s (r stronger)) (v 0)) next (out.rename r) ?_
  intro n Θ s v zf₂ step atNext
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  let new := v 0
  have typed := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass codeType)
  have atNames := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass namesList)
  have atNew := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ atNext
  have existsQuery := SyntaxMixedFormulaOutputInduction.actual_exists zf₂ (e w) (e names) new
    (e a) (e f) (e z) (e b) (e code) (of_eq (omega_rename _ e) (pass hw))
    (.conjI typed (.conjI atNames atNew))
  apply of_eq (rename_comp out r s).symm
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun t u =>
    SyntaxMixedFormulaJudgmentSyntax.substituted (t (e w)) (t (e names)) (t new) (t (e a)) (t (e f)) (t (e z)) (t (e b)) (t (e code)) (u 0))
    existsQuery (out.rename e) ?_
  intro d Ξ t u zf₃ lift query
  let g := t ∘ e
  let p := t ∘ s
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have carry {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J s t) (lift (step pr))
  exact of_eq (rename_comp out e t).symm (use g zf₃ keep ⟨p prior, t new, u 0,
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ p) (carry priorType),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ p) (carry atPrior),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ p) (carry self),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (lift atNext), query⟩)

/-- Put the positive proof of q ≤ p in the orientation accepted by the
original monotonicity runtime, using the actual columns of p and q. -/
private theorem with_reverse_challenge_order {m} {Γ : Context m}
    {w z f j b one head free G q p column : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hp : Derives Γ (SyntaxTermSyntax.term w z b p))
    (prior : Derives Γ (ForcingReflexiveImages.replacement w f z b free j p free))
    (middle : Derives Γ (ForcingReflexiveImages.replacement w f z b free j q column))
    (direct : ForcingSeparationChallenge.ChallengeGuard true SchemaOrder Γ w z f b one head free G q)
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ForcingSeparationChallenge.StrengtheningOrder SchemaOrder Δ
        (r w) (r z) (r f) (r b) (r one) (r head) (r column) (r G) (r p) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let R := ForcingExistGuardsCode.reverseOrder SchemaOrder
  have list := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ middle
  refine ForcingDensityGuards.with_direct_witness_guard zf true R w z one f b head p column
    hw hf headType hp list out ?_
  intro l Δ r raw result zf₁ move opened
  let before := direct.map r move
  have old := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move prior)
  have new := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move middle)
  have same := ForcingDensityGuards.rejected_density_orders_agree zf₁ SchemaOrder
    (r w) (r z) (r f) (r b) (r free) (r free) (r column) (r j) (r q) (r p)
    (r one) (r one) (r head) (r head) raw before.raw result before.result
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ old)
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hq))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hp)) old new opened before.opened
  exact use r zf₁ move ⟨raw, result, opened,
    ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same) before.positive⟩

def Queries.ReverseAtChallenge {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (Bot : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw Q : Fin l), ZFContext.Evidence Δ →
    (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
    ∀ v : ForcingSeparationMember.RejectedEntry SchemaOrder Δ (r w) (r z) (r q.filtered.width)
      (r b) (r nil) (r q.filtered.images) raw Q (r G),
      ∀ (one T S rawWitness witnessResult : Fin l),
      ∀ accepted : ForcingSeparationMember.ChallengeEntry SchemaOrder Δ (r w) (r z) (r q.source.width)
        v.opened.scope one T S rawWitness witnessResult v.opened.guard.localGuard,
      ∀ D V : Fin l,
      ForcingSeparationMember.RejectionFields SchemaOrder Δ (r w) (r z) (r q.filtered.width)
        accepted.label.scope v.opened.next D V accepted.label.guard.localGuard →
      (∀ i, ForcingCollectionGround.IndexQuery Δ (ForcingSeparationMember.challengeField SchemaOrder i)
        (r w) (r z) (r q.source.width) accepted.label.scope accepted.label.next
        (accepted.label.outputs 7) (accepted.label.images 9) accepted.label.guard.localGuard) →
      ∀ terms : ForcingSeparationMember.ChallengeOperands Δ (r w) (r z) accepted.label.scope (accepted.label.outputs 7)
        one accepted.stronger.next accepted.child.next,
      ∀ bodyNames bodyFree : Fin l,
      Derives Δ (ForcingAtomicMonoImages.route 0 3 (r w) D (accepted.label.outputs 7)) →
      ForcingAtomicMonoImages.AtomicSuffix Δ 40 (r w) bodyFree V →
      ForcingSeparationMember.PositiveSubstitution Δ (r w) (r z) (r f) accepted.label.scope
        (r a) bodyNames bodyFree (r q.body) accepted.label.guard.localGuard →
      ForcingAtomicMonoImages.AtomicSuffix Δ 40 (r w) bodyFree (accepted.label.images 9) →
      ∀ body : BodyAtStrengthening Δ (r w) (r z) (r f) (r j) accepted.label.scope (r a)
        bodyNames bodyFree (r q.body) terms.stronger,
      ∀ member : ForcingSeparationChallenge.StrengtheningMember SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        one bodyFree accepted.label.guard.localGuard terms.stronger,
      ForcingSeparationChallenge.StrengtheningOrder SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        one member.head body.column accepted.label.guard.localGuard terms.challenge →
      ∀ preorderTable : Fin l,
      ForcingSeparationMember.PreorderAt SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        preorderTable bodyFree accepted.label.guard.localGuard →
      ForcingSeparationChallenge.ChallengeGuard false SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        one member.head bodyFree accepted.label.guard.localGuard terms.challenge →
      ∀ middle : BodyAtStrengthening Δ (r w) (r z) (r f) (r j) accepted.label.scope (r a)
        bodyNames bodyFree (r q.body) terms.challenge,
      ForcingSeparationChallenge.StrengtheningOrder SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        one member.head middle.column accepted.label.guard.localGuard body.prior →
      ForcingSeparationChallenge.ChallengeGuard false SchemaOrder Δ (r w) (r z) (r f) accepted.label.scope
        one member.head bodyFree accepted.label.guard.localGuard body.prior →
      root Δ (r w) (r z) accepted.label.scope accepted.label.guard.localGuard (r Bot)

/-- Open the counterexample to the actual filtered member. The carrier
premise comes from the positive source member through their common suffix. -/
theorem Queries.refute_reverse {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR Bot : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (winner : q.memberWitness true)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (selected : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil free))
    (preorder : ForcingSeparationMember.PreorderAt SchemaOrder Γ w z f b nil free G)
    (original : root Γ w z b G QR) (reject : Derives Γ (InternalProofCurry.result (OriginalAxiomCodeTest.test false) w z b G QL Bot))
    (use : q.ReverseAtChallenge Bot) :
    root Γ w z b G Bot := by
  have bodyRoot := ((q.roots id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr)).mp original).2
  refine q.filtered.refute_at_rejected_challenge zf hw hz gt bot reject ?_ ?_
  · intro l Δ r cv C zf₁ move quote actual
    exact (q.source.map r move).carrier_from_other (q.filtered.map r move) (winner.carrier.map r move) zf₁
      (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move size))
      (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)) quote actual
  · intro l Δ r raw Q zf₁ move negative
    let out := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z)
      negative.opened.scope negative.opened.guard.localGuard (r Bot)
    refine negative.with_source_at_q (winner.stronger.map r move) zf₁
      (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) out ?_
    intro n Θ s zf₂ lift positive
    let e := s ∘ r
    have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
    let bad : ForcingSeparationMember.RejectedEntry SchemaOrder Θ (e w) (e z) (e q.filtered.width)
        (e b) (e nil) (e q.filtered.images) (s raw) (s Q) (e G) :=
      ⟨negative.opened.map s lift⟩
    have wt := of_eq (omega_rename _ e) (pass hw)
    have zt := of_eq (empty_rename _ e) (pass hz)
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ s).symm
    let stop := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (e w) (e z)
      bad.opened.scope bad.opened.guard.localGuard (e Bot)
    refine ForcingSeparationChallenge.with_membership_witness bad positive zf₂ wt zt
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass q.filtered.size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass q.source.size))
      (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (pass tables))
      (ForcingAtomicMonoImages.AtomicSuffix.map q.filtered.suffix e pass)
      (ForcingAtomicMonoImages.AtomicSuffix.map q.source.suffix e pass) stop ?_
    intro d Ξ t zf₃ step sameChallenge accepted
    let v := t ∘ e
    have carry {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (step (pass pr))
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ t).symm
    refine ForcingSeparationMember.refute_challenge zf₃
      (of_eq (omega_rename _ v) (carry hw)) (of_eq (empty_rename _ v) (carry hz))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ t) (step bad.opened.guard.typed))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ v) (carry bot)) accepted ?_
    intro h Λ u zf₄ extend witnesses
    let final := u ∘ v
    have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J v u) (extend (carry pr))
    let end_ := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (final w) (final z)
      witnesses.label.scope witnesses.label.guard.localGuard (final Bot)
    refine ForcingSeparationMember.ChallengeEntry.with_fields witnesses zf₄
      (of_eq (omega_rename _ final) (keep hw)) (of_eq (empty_rename _ final) (keep hz)) end_ ?_
    intro m₂ Ψ j₁ zf₆ step_ fields
    let r₁ := j₁ ∘ final
    have send₂ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J final j₁) (step_ (keep pr))
    let v₀ := (bad.opened.map t step).map u extend
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ j₁).symm
    let fromQ := j₁ ∘ u ∘ t
    have fromSource {J : Formula n} (pr : Derives Θ J) : Derives Ψ (J.rename fromQ) :=
      of_eq (rename_comp J t (j₁ ∘ u))
        (of_eq (rename_comp (J.rename t) u j₁) (step_ (extend (step pr))))
    let acceptedNow := witnesses.map j₁ step_
    let rejectedNow := v₀.map j₁ step_
    let outNow := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r₁ w) (r₁ z)
      acceptedNow.label.scope acceptedNow.label.guard.localGuard (r₁ Bot)
    let bodyAtP : ForcingSeparationMember.PositiveSubstitution Ψ (r₁ w) (r₁ z) (r₁ f) (r₁ b) (r₁ a)
        (r₁ names) (r₁ free) (r₁ q.body) (r₁ G) :=
      ⟨r₁ q.atBody, of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r₁) (send₂ (.conjR (.conjR q.rhs))),
        of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r₁) (send₂ bodyRoot)⟩
    refine ForcingSeparationMember.with_preorder_substitution_at_witness rejectedNow bodyAtP (preorder.map r₁ send₂)
      zf₆ (of_eq (empty_rename _ r₁) (send₂ hz)) outNow ?_
    intro d₂ Λ₁ shiftρ qImages zf₇ advance boundMap freeMap shiftData atChallenge _ preAtChallenge
    let r₂ := shiftρ ∘ r₁
    let srcMap := shiftρ ∘ fromQ
    have carry₃ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r₁ shiftρ) (advance (send₂ pr))
    have sourceData := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ positive.raised srcMap)
      (of_eq (rename_comp _ fromQ shiftρ) (advance (fromSource positive.shifted)))
    have sameBound : qImages 2 = srcMap (positive.raised 2) :=
      boundMap.trans (congrArg srcMap positive.boundMap).symm
    have sameFree : qImages 3 = srcMap (positive.raised 3) :=
      freeMap.trans (congrArg srcMap positive.freeMap).symm
    have h42 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r₂) (carry₃ size)
    have h44 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r₂) (carry₃ q.source.size)
    have atQ : ForcingAtomicMonoImages.AtomicSuffix Λ₁ 40 (r₂ w) (qImages 9) (srcMap (positive.raised 9)) :=
      fun i => ForcingCollectionGround.background_after_opening_at_maps zf₇ shiftData sourceData
        (sameBound ▸ Derives.eqRefl _) (sameFree ▸ Derives.eqRefl _) h42 h44 i
        ⟨i.val+2, Nat.add_lt_add_right i.isLt 2⟩ (ForcingAtomicMonoImages.AtomicSuffix.map q.source.suffix r₂ carry₃ i)
    let dst := rejectedNow.map shiftρ advance
    have rejectData := Derives.conjL (.conjR dst.opened)
    have h44' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r₂) (carry₃ q.filtered.size)
    have zero := of_eq (empty_rename _ r₂) (carry₃ hz)
    have sourceOne := SyntaxNumeralSyntax.intro_succ 0 _ _ zero
      (of_eq (successor_rename _ _ srcMap) (of_eq (rename_comp _ fromQ shiftρ) (advance (fromSource positive.next))))
    have rejectOne := SyntaxNumeralSyntax.intro_succ 0 _ _ zero dst.nextAt
    let rejectedHere := (((bad.clause_query.map t step).map u extend).map j₁ step_).map shiftρ advance
    have matchTerm := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ (shiftρ ∘ j₁ ∘ u))
      (of_eq (rename_comp _ (j₁ ∘ u) shiftρ) (advance
        (of_eq (rename_comp _ u j₁) (step_ (extend sameChallenge)))))
    let rejectionAtQ : ForcingSeparationMember.AlignedRejection SchemaOrder Λ₁ (r₂ w) (r₂ z)
        (r₂ q.filtered.width) dst.scope dst.next (srcMap positive.table) (qImages 9) dst.guard.localGuard 0 :=
      ⟨dst.outputs 7, dst.images 9, rejectedHere, matchTerm,
        fun i => ForcingCollectionGround.background_after_opening_at_maps zf₇ shiftData rejectData
          (boundMap ▸ Derives.eqRefl _) (freeMap ▸ Derives.eqRefl _) h42 h44' i
          ⟨i.val+2, Nat.add_lt_add_right i.isLt 2⟩ (ForcingAtomicMonoImages.AtomicSuffix.map q.filtered.suffix r₂ carry₃ i)⟩
    refine ForcingSeparationMember.EntryAt.with_routed_substitution (acceptedNow.map shiftρ advance) atChallenge
      preAtChallenge rejectionAtQ zf₇ zero h42 h44 h44' rejectOne sourceOne atQ (outNow.rename shiftρ) ?_
    intro d₃ Ω t₃ matrixNames matrixFree zf₈ push matrixAtP routes preorderTable preAtP alignedRejection
    let last := t₃ ∘ shiftρ
    let r₃ := last ∘ r₁
    have passFinal {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r₁ last)
      (of_eq (rename_comp (J.rename r₁) shiftρ t₃) (push (advance (send₂ pr))))
    have stepFinal {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J shiftρ t₃) (push (advance pr))
    apply of_eq (rename_comp outNow shiftρ t₃).symm
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ last).symm
    let acceptedFinal := acceptedNow.map last stepFinal
    let vOne := last (j₁ (u (t positive.one)))
    have oneAt : Derives Ω (SyntaxNumeralSyntax.numeral 1 vOne) :=
      SyntaxNumeralSyntax.intro_succ 0 _ _ (of_eq (empty_rename _ r₃) (passFinal hz))
        (of_eq (successor_rename _ _ (last ∘ fromQ))
          (of_eq (rename_comp _ fromQ last) (stepFinal (fromSource positive.next))))
    let result := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r₃ w) (r₃ z)
      acceptedFinal.label.scope acceptedFinal.label.guard.localGuard (r₃ Bot)
    change Derives Ω result
    refine ForcingSeparationMember.ChallengeEntry.with_operands acceptedFinal zf₈
      (of_eq (omega_rename _ r₃) (passFinal hw)) oneAt result ?_
    intro k Ξ₁ ρ zf₉ move₉ terms
    let κ := ρ ∘ last
    let r₄ := ρ ∘ r₃
    have pass₄ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r₃ ρ) (move₉ (passFinal pr))
    have step₄ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J last ρ) (move₉ (stepFinal pr))
    let localRow : ForcingSeparationMember.PositiveSubstitution Ξ₁ (r₄ w) (r₄ z) (r₄ f)
        (ρ acceptedFinal.label.scope) (r₄ a) (ρ matrixNames) (ρ matrixFree) (r₄ q.body)
        (ρ acceptedFinal.label.guard.localGuard) :=
      ⟨ρ matrixAtP.result, of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ ρ) (move₉ matrixAtP.query),
        of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ) (move₉ matrixAtP.positive)⟩
    refine with_body_at_strengthening zf₉ (of_eq (omega_rename _ r₄) (pass₄ hw))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r₄) (pass₄ size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r₄) (pass₄ selected)) terms.strongerType localRow
      (result.rename ρ) ?_
    intro k₂ Ω₂ σ zf₁₀ move₁₀ atStronger
    let ν := σ ∘ κ
    let e₅ := σ ∘ r₄
    have pass₅ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r₄ σ) (move₁₀ (pass₄ pr))
    have step₅ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J κ σ) (move₁₀ (step₄ pr))
    apply of_eq (rename_comp result ρ σ).symm
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ (σ ∘ ρ)).symm
    let witness := acceptedNow.map ν step₅
    let operands := terms.map σ move₁₀
    let newNames := σ (ρ matrixNames)
    let newFree := σ (ρ matrixFree)
    let oldRow : ForcingSeparationMember.PositiveSubstitution Ω₂ (e₅ w) (e₅ z) (e₅ f)
        witness.label.scope (e₅ a) newNames newFree (e₅ q.body) witness.label.guard.localGuard :=
      ⟨σ localRow.result,
        of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ σ) (move₁₀ localRow.query),
        of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ σ) (move₁₀ localRow.positive)⟩
    have fromOmega {J : Formula d₃} (pr : Derives Ω J) :=
      of_eq (rename_comp J ρ σ) (move₁₀ (move₉ pr))
    have atOne := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (σ ∘ ρ)) (fromOmega oneAt)
    have atTwo := SyntaxNumeralSyntax.intro_succ 1 _ _ atOne witness.stronger.nextAt
    have atThree := SyntaxNumeralSyntax.intro_succ 2 _ _ atTwo witness.child.nextAt
    have atFour := SyntaxNumeralSyntax.intro_succ 3 _ _ atThree witness.label.nextAt
    have prior := ForcingAtomicMonoImages.AtomicSuffix.map routes (σ ∘ ρ) fromOmega
    have wt := of_eq (omega_rename _ e₅) (pass₅ hw)
    have list := Derives.conjR (.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf₁₀ _ _ _ _ _ _ _ _ _ wt oldRow.query))
    let stop := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (e₅ w) (e₅ z)
      witness.label.scope witness.label.guard.localGuard (e₅ Bot)
    change Derives Ω₂ stop
    refine ForcingSeparationChallenge.with_strengthening_member zf₁₀ ((fields 0).map ν step₅) wt
      (of_eq (empty_rename _ e₅) (pass₅ hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₅) (pass₅ size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₅) (pass₅ q.source.size))
      atOne atTwo atFour list operands.strongerType operands.strongerAt prior stop ?_
    intro d₄ Ω₃ τ zf₁₁ lift₁₁ strongerMember
    let μ := τ ∘ ν
    let e₆ := τ ∘ e₅
    have send₆ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e₅ τ) (lift₁₁ (pass₅ pr))
    have step₆ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J ν τ) (lift₁₁ (step₅ pr))
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ τ).symm
    let localWitness := acceptedNow.map μ step₆
    let localTerms := operands.map τ lift₁₁
    let after := atStronger.map τ lift₁₁
    have atMemberOne := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (lift₁₁ atOne)
    have atMemberTwo := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (lift₁₁ atTwo)
    have atMemberThree := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (lift₁₁ atThree)
    have atMemberFour := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (lift₁₁ atFour)
    let endGuard := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (e₆ w) (e₆ z)
      localWitness.label.scope localWitness.label.guard.localGuard (e₆ Bot)
    change Derives Ω₃ endGuard
    refine ForcingSeparationChallenge.with_strengthening_order zf₁₁ ((fields 1).map μ step₆)
      (of_eq (omega_rename _ e₆) (send₆ hw)) (of_eq (empty_rename _ e₆) (send₆ hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₆) (send₆ size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₆) (send₆ selected))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₆) (send₆ q.source.size))
      atMemberOne atMemberTwo atMemberThree atMemberFour strongerMember.typedHead localTerms.challengeType
      localTerms.challengeAt localTerms.strongerAt after.nextColumn
      (ForcingAtomicMonoImages.AtomicSuffix.map prior τ lift₁₁) endGuard ?_
    intro d₅ Ω₄ ξ zf₁₂ lift₁₂ strongerOrder
    let γ := ξ ∘ τ
    let e₇ := ξ ∘ e₆
    let tail := ξ ∘ μ
    have send₇ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e₆ ξ) (lift₁₂ (send₆ pr))
    have step₇ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J μ ξ) (lift₁₂ (step₆ pr))
    have liftOuter {J : Formula k₂} (pr : Derives Ω₂ J) := of_eq (rename_comp J τ ξ) (lift₁₂ (lift₁₁ pr))
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ξ).symm
    let current := acceptedNow.map tail step₇
    let reply := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (e₇ w) (e₇ z)
      current.label.scope current.label.guard.localGuard (e₇ Bot)
    change Derives Ω₄ reply
    let aligned := (alignedRejection.map (σ ∘ ρ) fromOmega).map γ liftOuter
    refine ForcingSeparationMember.with_rejection_fields zf₁₂ (of_eq (omega_rename _ e₇) (send₇ hw))
      (of_eq (empty_rename _ e₇) (send₇ hz)) current.label.guard.typed aligned.clause reply ?_
    intro d₆ Ω₅ δ zf₁₃ lift₁₃ rejection
    let lastScope := δ ∘ tail
    let assignment := δ ∘ γ
    let e₈ := δ ∘ e₇
    have send₈ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e₇ δ) (lift₁₃ (send₇ pr))
    have step₈ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J tail δ) (lift₁₃ (step₇ pr))
    have liftBody {J : Formula k₂} (pr : Derives Ω₂ J) := of_eq (rename_comp J γ δ) (lift₁₃ (liftOuter pr))
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ δ).symm
    let rejectedEntry := rejectedNow.map lastScope step₈
    let witness := acceptedNow.map lastScope step₈
    let view := aligned.map δ lift₁₃
    let term := operands.map assignment liftBody
    let sMember := strongerMember.map (δ ∘ ξ) (fun pr => of_eq (rename_comp _ ξ δ) (lift₁₃ (lift₁₂ pr)))
    let old := oldRow.map assignment liftBody
    let newer := atStronger.map assignment liftBody
    let base := (preAtP.map (σ ∘ ρ) fromOmega).map assignment liftBody
    let next := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (e₈ w) (e₈ z)
      witness.label.scope witness.label.guard.localGuard (e₈ Bot)
    change Derives Ω₅ next
    have zero := of_eq (empty_rename _ e₈) (send₈ hz)
    have rejectOne := SyntaxNumeralSyntax.intro_succ 0 _ _ zero rejectedEntry.nextAt
    refine ForcingSeparationChallenge.with_challenge_guards zf₁₃ rejection
      (of_eq (omega_rename _ e₈) (send₈ hw)) zero
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₈) (send₈ size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₈) (send₈ selected))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₈) (send₈ q.filtered.size))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ assignment) (liftBody atOne)) rejectOne
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ assignment) (liftBody atThree))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ assignment) (liftBody list))
      sMember.typedHead term.challengeType term.challengeAt newer.priorTerm newer.priorAt view.boundRoute view.freeRoutes next ?_
    intro d₇ Ω₆ β zf₁₄ lift₁₄ qMember qBelow pMember
    let last := β ∘ lastScope
    let e₉ := β ∘ e₈
    let tableMap := β ∘ assignment
    have send₉ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e₈ β) (lift₁₄ (send₈ pr))
    have step₉ {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J lastScope β) (lift₁₄ (step₈ pr))
    have liftTable {J : Formula k₂} (pr : Derives Ω₂ J) := of_eq (rename_comp J assignment β) (lift₁₄ (liftBody pr))
    let localTerms := term.map β lift₁₄
    let localBody := newer.map β lift₁₄
    let sGuard := sMember.map β lift₁₄
    have omega₉ := of_eq (omega_rename _ e₉) (send₉ hw)
    have zero₉ := of_eq (empty_rename _ e₉) (send₉ hz)
    have width₉ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₉) (send₉ size)
    have selected₉ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e₉) (send₉ selected)
    refine with_body_at_strengthening zf₁₄ omega₉ width₉ selected₉ localTerms.challengeType
      (old.map β lift₁₄) (next.rename β) ?_
    intro d₈ Ω₇ η zf₁₅ lift₁₅ middle
    let priorAt := localBody.map η lift₁₅
    let qAt := localTerms.map η lift₁₅
    let sAt := sGuard.map η lift₁₅
    have after := with_reverse_challenge_order zf₁₅ (of_eq (omega_rename _ η) (lift₁₅ omega₉))
      (of_eq (empty_rename _ η) (lift₁₅ zero₉))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ η) (lift₁₅ width₉))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ η) (lift₁₅ selected₉))
      sAt.typedHead qAt.challengeType priorAt.priorTerm priorAt.priorColumn middle.nextColumn
      (qBelow.map η lift₁₅) ((next.rename β).rename η)
    refine after ?_
    intro d₉ Ω₈ ρ₉ zf₁₆ lift₁₆ order
    let strengthen := ρ₉ ∘ η
    let all := strengthen ∘ β
    let last' := strengthen ∘ last
    let e := strengthen ∘ e₉
    let tm := strengthen ∘ tableMap
    have carry {J : Formula d₇} (pr : Derives Ω₆ J) :=
      of_eq (rename_comp J η ρ₉) (lift₁₆ (lift₁₅ pr))
    have send {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e₉ strengthen) (carry (send₉ pr))
    have step {J : Formula m₂} (pr : Derives Ψ J) := of_eq (rename_comp J last strengthen) (carry (step₉ pr))
    have advance {J : Formula k₂} (pr : Derives Ω₂ J) :=
      of_eq (rename_comp J tableMap strengthen) (carry (liftTable pr))
    have direct {J : Formula d₆} (pr : Derives Ω₅ J) := of_eq (rename_comp J β strengthen) (carry (lift₁₄ pr))
    apply of_eq (rename_comp (next.rename β) η ρ₉).symm
    apply of_eq (rename_comp next β strengthen).symm
    change Derives Ω₈ (next.rename all)
    apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ all).symm
    exact use e (last' (j₁ (u (t (s raw))))) (last' (j₁ (u (t (s Q))))) zf₁₆ send
      ⟨rejectedNow.map last' step⟩ (last' (j₁ (u (t positive.one)))) (last' (j₁ (u (t (positive.table)))))
      (last' (j₁ (u (t (positive.raised 9))))) (last' (j₁ (u accepted.raw))) (last' (j₁ (u accepted.result)))
      (acceptedNow.map last' step) (all view.table) (all view.free) (rejection.map all direct)
      (fun i => (fields i).map last' step) (term.map all direct) (tm newNames) (tm newFree)
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ all) (direct view.boundRoute))
      (ForcingAtomicMonoImages.AtomicSuffix.map view.freeRoutes all direct)
      (old.map all direct) (ForcingAtomicMonoImages.AtomicSuffix.map prior tm advance)
      (newer.map all direct) (sMember.map all direct)
      ((strongerOrder.map δ lift₁₃).map all direct) (tm (σ (ρ preorderTable))) (base.map all direct)
      (qMember.map strengthen carry) (middle.map ρ₉ lift₁₆) order (pMember.map strengthen carry)

/-- Only the transfer between the explicit density clauses and the evaluated
arbitrary matrix is needed from the source proof of membership. -/
def Queries.Transfer {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (reverse : Bool) : Prop :=
  let left := root Γ w z b G q.filtered.result
  let both := root Γ w z b G q.source.result ∧ root Γ w z b G q.atBody
  if reverse then both → left else left → both

theorem Queries.apply_transfer {m} {Γ : Context m} {w z f j a b matrix right names free nil G QL QR : Fin m}
    (zf : ZFContext.Evidence Γ) (q : Queries Γ w z f j a b matrix right names free nil G QL QR) (reverse : Bool)
    (transfer : q.Transfer reverse) :
    root Γ w z b G (if reverse then QR else QL) → root Γ w z b G (if reverse then QL else QR) := by
  have left := q.filtered.law id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr)
  have old := q.source.law id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr)
  have both := q.roots id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr)
  cases reverse with
  | false =>
    intro lhs
    obtain ⟨member, matrix⟩ := transfer (left.mp lhs)
    exact both.mpr ⟨old.mpr member, matrix⟩
  | true =>
    intro rhs
    obtain ⟨member, matrix⟩ := both.mp rhs
    exact left.mpr (transfer ⟨old.mp member, matrix⟩)

theorem with_queries {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j a A b matrix left right names free nil G QL QR : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (member : Derives Γ (ForcingCollectionFamilyCompiler.memberProgram SchemaOrder w z a left 1))
    (parts : Derives Γ (rightParts w z f j a A matrix right))
    (leftAt : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w names free a f z b left QL))
    (rightAt : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w names free a f z b right QR))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Queries Δ (r w) (r z) (r f) (r j) (r a) (r b) (r matrix) (r right) (r names) (r free) (r nil) (r G) (r QL) (r QR) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_right_query zf hw hz guard parts rightAt out ?_
  intro l Δ r atom body M P zf₁ move src compiled rhs roots
  refine ForcingSeparationMember.at_program zf₁ SchemaOrder (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move blank))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard)) src (.conjL (.conjR rhs)) (out.rename r) ?_
  intro n Θ s zf₂ step old
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingSeparationMember.at_program zf₂ SchemaOrder (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass blank))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass guard))
    (of_eq (ForcingCollectionFamilyCompiler.memberProgram_rename (index := 1) _ _ _ _ _ e) (pass member))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass leftAt)) (out.rename e) ?_
  intro d Ξ t zf₃ lift filtered
  let g := t ∘ e
  let ts := t ∘ s
  have pass₃ {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have carry {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J s t) (lift (step pr))
  let orig := old.map t lift
  have wt := of_eq (omega_rename _ g) (pass₃ hw)
  have zt := of_eq (empty_rename _ g) (pass₃ hz)
  have same := StructuralListFieldValues.unique zf₃ _ _ _ _ _ wt
    (OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic zf₃).base.extensionality wt zt) filtered.first orig.first
  apply of_eq (rename_comp out e t).symm
  apply use g zf₃ pass₃
  refine ⟨ts atom, ts body, ts M, ts P, filtered, orig, same,
    of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ ts) (carry compiled),
    of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ ts) (carry rhs), ?_⟩
  intro h Λ u zf₄ extend
  exact roots (u ∘ ts) zf₄ (fun pr => of_eq (rename_comp _ ts u) (extend (carry pr)))

end PPAC.Migration.ForcingSeparationPoint
