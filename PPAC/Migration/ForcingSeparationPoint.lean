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
                    (ForcingLogicalCode.binary 3 SchemaOrder w B C f j (v 4) (v 6) (v 2)))))))))))

theorem fields_rename {m l} (w z f j A B C equation forced : Fin m)
    (env : Fin 3 → Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (fields w z f j A B C equation forced env v).rename r =
      fields (r w) (r z) (r f) (r j) (r A) (r B) (r C) (r equation) (r forced) (r ∘ env) (r ∘ v) := by
  simp only [fields, Formula.rename, successor_rename, HornExprSyntax.graph_rename,
    SyntaxLogicalSyntax.singleCode_rename, SyntaxLogicalSyntax.binaryCode_rename, ForcingCodeRecursion.compiled_rename,
    ForcingLogicalCode.universal_rename, ForcingLogicalCode.binary_rename, Function.comp_apply] <;> rfl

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

theorem from_equation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z f j A B C matrix copy equation forced : Fin m}
    (hw : Derives Γ (omega w)) (hC : Derives Γ (.mem C w))
    (succB : Derives Γ (successor B A)) (succC : Derives Γ (successor C B))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph ForcingFilterAssignment.filteredEquation w
      (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j A equation forced)) :
    Derives Γ (row w z f j A B C equation forced (ForcingSchemaSeparation.ParentInputs matrix copy)) := by
  let env := ForcingSchemaSeparation.ParentInputs matrix copy
  let out := row w z f j A B C equation forced env
  refine ForcingCollectionFamilyCompiler.with_universal_binary zf 3 ForcingFilterAssignment.pointEquation rfl
    SchemaOrder SchemaDomain env hw inputs succB succC hC graph compiled out ?_
  intro l Δ r D _ raw left right value X Y _ _ next _ atRaw atLeft atRight binder iffCode allCode compiledRaw compiledLeft compiledRight iffOut
  let vals : Fin 7 → Fin l := Fin.cases D (Fin.cases raw (Fin.cases value (Fin.cases left (Fin.cases X (SyntaxAtomSyntax.two right Y)))))
  change Derives Δ ((row w z f j A B C equation forced env).rename r)
  rw [row_rename]
  apply HornBinderRules.intro_many 7 _ vals
  have envAt : HornBinderSyntax.assign 7 vals ∘ (old 7 ∘ (r ∘ env)) = r ∘ env := funext (fun i => assign_old 7 vals (r (env i)))
  have slots : HornBinderSyntax.assign 7 vals ∘ slot 7 = vals := funext (assign_slot 7 vals)
  rw [fields_rename]
  simp only [assign_old, envAt, slots, fields]
  exact .conjI next (.conjI atRaw (.conjI binder (.conjI compiledRaw (.conjI allCode
    (.conjI atLeft (.conjI atRight (.conjI iffCode (.conjI compiledLeft (.conjI compiledRight iffOut)))))))))

end PPAC.Migration.ForcingSeparationPoint
