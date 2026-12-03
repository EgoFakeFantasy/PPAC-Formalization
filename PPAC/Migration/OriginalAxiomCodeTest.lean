import PPAC.Migration.SchemaShellTyping
import PPAC.Migration.Internal.FixedAxiomTableSyntax

/-! Original ZF/U certificate trees and the actual six-rule axiom-row interface.
The code here is the Quine value of the ORIGINAL certificate tree, not the
NatPacket byte serialization used by the older fixed-packet partial test.
All counts, bodies, scopes and compiler witnesses remain internal objects.
This module does not assert the final internal Proof/Con reduction. -/
namespace PPAC.Migration.OriginalAxiomCodeTest
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeAxiomCertificateData (fixedFormula fixedTag)

def schemaTag (collection : Bool) : Nat := if collection then 9 else 8

def fixedBranch {m} (kind : Fin 10) (w certificate formula : Fin m) : Source.Formula m :=
  (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 certificate).conj
    (PureQuotationSyntax.formula (fixedFormula kind) w formula)

def fixedTable {m} (target : Bool) (w certificate formula : Fin m) : Source.Formula m :=
  LogicalAllPatterns.disjoin ((FixedAxiomTableSyntax.kinds target).map (fun kind => fixedBranch kind w certificate formula))

/-- env: count, raw body, empty zero, four original scope successors, count leaf. -/
def schemaMatrix {m} (collection : Bool) (w certificate formula : Fin m) (env : Fin 8 → Fin m) : Source.Formula m :=
  (Source.Formula.mem (env 0) w).conj
    ((empty (env 2)).conj
      ((SchemaIndexSyntax.chain (env 0) (fun i => env (Fin.natAdd 3 i).castSucc)).conj
        ((SyntaxNodeSyntax.scalar w (env 0) (env 7)).conj
          ((SyntaxNodeSyntax.constructor 2 (schemaTag collection) w (SetLanguage.args2 (env 7) (env 1)) certificate).conj
            ((ProjectSourceCodeSyntax.sourceCode w (env 1)
              (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) (fun i => env (Fin.natAdd 3 i).castSucc)) (env 2)).conj
                (SchemaAxiomCompilation.schemaResult collection w (env 0) (env 2) (env 1) formula (fun i => env (Fin.natAdd 3 i).castSucc)))))))

def schemaBody {m} (collection : Bool) (w certificate formula : Fin m) : Source.Formula (m+8) :=
  schemaMatrix collection (old 8 w) (old 8 certificate) (old 8 formula) (slot 8)

def schemaBranch {m} (collection : Bool) (w certificate formula : Fin m) : Source.Formula m :=
  existsMany 8 (schemaBody collection w certificate formula)

def table {m} (target : Bool) (w certificate formula : Fin m) : Source.Formula m :=
  (fixedTable target w certificate formula).disj
    ((schemaBranch false w certificate formula).disj (schemaBranch true w certificate formula))

def rowBody {m} (target : Bool) (w row : Fin m) : Source.Formula (m+2) :=
  (SyntaxNodeSyntax.constructor 2 0 (old 2 w) (SetLanguage.args2 (slot 2 0) (slot 2 1)) (old 2 row)).conj
    (table target (old 2 w) (slot 2 0) (slot 2 1))

def rowTest {m} (target : Bool) (w row : Fin m) : Source.Formula m := existsMany 2 (rowBody target w row)

def test (target : Bool) : Source.Formula 1 := .ex
  ((omega (Fin.last 1)).conj (rowTest target (Fin.last 1) (0 : Fin 1).castSucc))

derive_rename fixedBranch {m l} (kind : Fin 10) (w certificate formula : Fin m) (r : Fin m → Fin l) by
  simp only [fixedBranch, Formula.rename, SyntaxNodeSyntax.constructor_rename, PureQuotationSyntax.formula_rename]
  rfl

derive_rename fixedTable {m l} (target : Bool) (w certificate formula : Fin m) (r : Fin m → Fin l) by
  unfold fixedTable
  rw [LogicalTableRenaming.disjoin_rename, List.map_map]
  apply congrArg LogicalAllPatterns.disjoin
  apply List.map_congr_left
  intro kind _
  exact fixedBranch_rename kind w certificate formula r

derive_rename schemaMatrix {m l} (collection : Bool) (w certificate formula : Fin m) (env : Fin 8 → Fin m) (r : Fin m → Fin l) by
  simp only [schemaMatrix, Formula.rename, empty_rename, SchemaIndexSyntax.chain_rename, SyntaxNodeSyntax.scalar_rename,
    SyntaxNodeSyntax.constructor_rename, ProofTreeEntryFacts.args2_map, ProjectSourceCodeSyntax.sourceCode_rename,
    SchemaAxiomCompilation.schemaResult_rename, SchemaIndexSyntax.sourceScope_map]

derive_rename schemaBranch {m l} (collection : Bool) (w certificate formula : Fin m) (r : Fin m → Fin l) by
  simp only [schemaBranch, schemaBody, existsMany_rename, schemaMatrix_rename, lift_old, lift_slot]

derive_rename table {m l} (target : Bool) (w certificate formula : Fin m) (r : Fin m → Fin l) by
  simp only [table, Formula.rename, fixedTable_rename, schemaBranch_rename]

derive_rename rowTest {m l} (target : Bool) (w row : Fin m) (r : Fin m → Fin l) by
  simp only [rowTest, rowBody, existsMany_rename, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    ProofTreeEntryFacts.args2_map, table_rename, lift_old, lift_slot]

theorem test_at {m} (target : Bool) (row : Fin m) :
    AxiomTestSyntax.holds (test target) row = .ex
      ((omega (Fin.last m)).conj (rowTest target (Fin.last m) row.castSucc)) := by
  simp only [AxiomTestSyntax.holds, test, Formula.rename, omega_rename, rowTest_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_schema {m} {Γ : Context m} (collection : Bool) (w c f : Fin m) (env : Fin 8 → Fin m)
    (h : Derives Γ (schemaMatrix collection w c f env)) : Derives Γ (schemaBranch collection w c f) := by
  apply HornBinderRules.intro_many 8 (schemaBody collection w c f) env
  exact of_eq (by simp only [schemaBody, schemaMatrix_rename, assign_old, assign_slot]) h

theorem intro_fixed {m} {Γ : Context m} (target : Bool) (kind : Fin 10) (hk : kind ∈ FixedAxiomTableSyntax.kinds target)
    (w c f : Fin m) (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c))
    (hf : Derives Γ (PureQuotationSyntax.formula (fixedFormula kind) w f)) : Derives Γ (table target w c f) :=
  .disjL (ProofTreeRootSyntax.disjoin_intro _ _ (List.mem_map.mpr ⟨kind,hk,rfl⟩) (.conjI hc hf))

theorem intro_schema_table {m} {Γ : Context m} (target collection : Bool) (w c f : Fin m)
    (h : Derives Γ (schemaBranch collection w c f)) : Derives Γ (table target w c f) := by
  cases collection
  · exact .disjR (.disjL h)
  · exact .disjR (.disjR h)

theorem table_inputs {m} {Γ : Context m} (target : Bool) (w c f d g : Fin m)
    (hc : Derives Γ (.equal c d)) (hf : Derives Γ (.equal f g)) (ht : Derives Γ (table target w c f)) :
    Derives Γ (table target w d g) := by
  let P := table target w.castSucc (Fin.last m) f.castSucc
  let Q := table target w.castSucc d.castSucc (Fin.last m)
  have hP0 : P.instantiate c = table target w c f := by simp only [P, Formula.instantiate, table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have hP1 : P.instantiate d = table target w d f := by simp only [P, Formula.instantiate, table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have hQ0 : Q.instantiate f = table target w d f := by simp only [Q, Formula.instantiate, table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have hQ1 : Q.instantiate g = table target w d g := by simp only [Q, Formula.instantiate, table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq hQ1 (Derives.eqSubst Q hf (of_eq hQ0.symm (of_eq hP1 (Derives.eqSubst P hc (of_eq hP0.symm ht)))))

theorem intro_row {m} {Γ : Context m} (target : Bool) (w row c f : Fin m)
    (hr : Derives Γ (SyntaxNodeSyntax.constructor 2 0 w (SetLanguage.args2 c f) row))
    (ht : Derives Γ (table target w c f)) : Derives Γ (rowTest target w row) := by
  apply HornBinderRules.intro_many 2 (rowBody target w row) (SetLanguage.args2 c f)
  exact of_eq (by simp only [rowBody, Formula.rename, SyntaxNodeSyntax.constructor_rename, table_rename,
    ProofTreeEntryFacts.args2_map, assign_old, assign_slot]; rfl) (.conjI hr ht)

/-- ALL internal row/certificate/formula codes, not just quoted standard rows. -/
theorem row_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (target : Bool) (w row c f : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (SyntaxNodeSyntax.constructor 2 0 w (SetLanguage.args2 c f) row)) :
    Derives Γ ((rowTest target w row).iff (table target w c f)) := by
  apply Derives.conjI
  · apply Derives.impI
    let E := rowTest target w row
    let B := rowBody target w row
    let Δ := Context.add B (raisedContext 2 (Context.add E Γ))
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    apply HornBinderRules.eliminate_many 2 B _ hE
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hZ2 := HornBinderRules.zf_body 2 (ZFContext.add hZ E) B
    have hw2 := of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 (add hw E) B)
    have hr2 : Derives Δ (SyntaxNodeSyntax.constructor 2 0 (old 2 w) (SetLanguage.args2 (old 2 c) (old 2 f)) (old 2 row)) :=
      of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, ProofTreeEntryFacts.args2_map]) (HornBinderRules.under_body 2 (add hr E) B)
    have e0 := ProofTreeConstructorFacts.field_equal hZ2 2 0 (old 2 w) (old 2 row)
      (SetLanguage.args2 (slot 2 0) (slot 2 1)) (SetLanguage.args2 (old 2 c) (old 2 f)) 0 hw2 (.conjL hB) hr2
    have e1 := ProofTreeConstructorFacts.field_equal hZ2 2 0 (old 2 w) (old 2 row)
      (SetLanguage.args2 (slot 2 0) (slot 2 1)) (SetLanguage.args2 (old 2 c) (old 2 f)) 1 hw2 (.conjL hB) hr2
    exact of_eq (table_rename target w c f (old 2)).symm
      (table_inputs target (old 2 w) (slot 2 0) (slot 2 1) (old 2 c) (old 2 f) e0 e1 (.conjR hB))
  · apply Derives.impI
    exact intro_row target w row c f (add hr _) (.hyp (Or.inl rfl))

theorem row_omega_subst {m} {Γ : Context m} (target : Bool) (w v row : Fin m)
    (he : Derives Γ (.equal w v)) (hr : Derives Γ (rowTest target w row)) : Derives Γ (rowTest target v row) := by
  let P := rowTest target (Fin.last m) row.castSucc
  have h0 : P.instantiate w = rowTest target w row := by simp only [P, Formula.instantiate, rowTest_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have h1 : P.instantiate v = rowTest target v row := by simp only [P, Formula.instantiate, rowTest_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq h1 (Derives.eqSubst P he (of_eq h0.symm hr))

theorem test_iff_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (target : Bool) (w row : Fin m)
    (hw : Derives Γ (omega w)) : Derives Γ ((AxiomTestSyntax.holds (test target) row).iff (rowTest target w row)) := by
  apply Derives.conjI
  · apply Derives.impI
    let E := AxiomTestSyntax.holds (test target) row
    let B := (omega (Fin.last m)).conj (rowTest target (Fin.last m) row.castSucc)
    let Δ := Context.add B (Context.image Formula.raise (Context.add E Γ))
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    apply Derives.exE (p := B) (of_eq (test_at target row) hE)
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hw1 := of_eq (omega_rename w Fin.castSucc) (under (add hw E) B)
    have he := OmegaAlgebra.unique (Fin.last m) w.castSucc (ZFContext.arithmetic (ZFContext.under (ZFContext.add hZ E) B)).base.extensionality (.conjL hB) hw1
    exact of_eq (by simp only [Formula.raise, rowTest_rename]) (row_omega_subst target (Fin.last m) w.castSucc row.castSucc he (.conjR hB))
  · apply Derives.impI
    apply of_eq (test_at target row).symm
    apply Derives.exI w
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, omega_rename, rowTest_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (add hw _) (.hyp (Or.inl rfl)))

def closedCode {m} (w f : Fin m) : Source.Formula m := .ex
  ((empty (Fin.last m)).conj (FormulaCodeSyntax.formulaCode w.castSucc f.castSucc (Fin.last m) (Fin.last m)))

derive_rename closedCode {m l} (w f) with r using
  [Formula.rename, empty_rename, FormulaCodeSyntax.formulaCode_rename, Formula.liftRen, Fin.lastCases_last,
   Fin.lastCases_castSucc]

theorem schemaBranch_typed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (collection : Bool) (w c f : Fin m)
    (hw : Derives Γ (omega w)) (h : Derives Γ (schemaBranch collection w c f)) : Derives Γ (closedCode w f) := by
  obtain_objects 8, hB : B := schemaBody collection w c f from h in Δ : Γ
  have hZ8 := HornBinderRules.zf_body 8 hZ B
  have hw8 := of_eq (omega_rename w (old 8)) (HornBinderRules.under_body 8 hw B)
  have ht := SchemaShellTyping.result_type hZ8 collection (old 8 w) (slot 8 0) (slot 8 2) (slot 8 1) (old 8 f)
    (fun i => slot 8 (Fin.natAdd 3 i).castSucc) hw8 (.conjL hB) (.conjL (.conjR hB))
      (.conjL (.conjR (.conjR hB))) (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hB))))))
  have ho : Derives Δ (closedCode (old 8 w) (old 8 f)) := by
    apply Derives.exI (slot 8 2)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, empty_rename, FormulaCodeSyntax.formulaCode_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjL (.conjR hB)) ht)
  exact of_eq (closedCode_rename w f (old 8)).symm ho

end PPAC.Migration.OriginalAxiomCodeTest
