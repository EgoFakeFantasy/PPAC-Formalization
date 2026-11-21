import PPAC.Migration.ForcingCollectionFamilyCompiler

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

end PPAC.Migration.ForcingSeparationPoint
