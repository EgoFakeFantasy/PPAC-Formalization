import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.Internal.ProjectCompilerCompleteConstructors
import PPAC.Migration.SetInduction
import PPAC.Migration.ForcingCodeTotal
import PPAC.Migration.Internal.HornExprBounds
import PPAC.Migration.Internal.IndexFormulaRenameBridge
import PPAC.Migration.Internal.SyntaxIdentityInduction
import PPAC.Migration.ForcingOpenCode

/-! Recover a Project schema body from an arbitrary bound-only pure code.
The recovered body is accepted by the existing compiler with the literal
pure code as its output. The induction and all code witnesses are in ZF. -/
namespace PPAC.Migration.SchemaBodyReification
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open ProjectCompilerRecursiveSyntax (casesAt codeMatrix parameters codeMatrix_at)
open ProjectCompilerCodeSyntax (compiled compiled_rename)
open NativeProofQuotation (eliminate_objects)
open SchemaIndexSyntax (targetScope targetScope_map)
open NaturalAdditionBounds (below below_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxRecDepth 32768

/-- An actual schema row is closed at the same empty scope used by the
forcing compiler, even when its internal parameter count is nonstandard. -/
theorem branch_type_in_scope {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (collection : Bool) (w z c n : Fin m) (hw : Derives Γ (omega w))
    (hz : Derives Γ (empty z)) (row : Derives Γ (OriginalAxiomCodeTest.schemaBranch collection w c n)) :
    Derives Γ (formulaCode w n z z) := by
  have closed := OriginalAxiomCodeTest.schemaBranch_typed hZ collection w c n hw row
  refine eliminate_objects hZ 1
    (fun r v => (empty (v 0)).conj (formulaCode (r w) (r n) (v 0) (v 0)))
    closed (formulaCode w n z z) ?_
  intro l Δ r v hZ₁ carry data
  have equal := OmegaUniversal.empty_unique (v 0) (r z)
    (ZFContext.arithmetic hZ₁).base.extensionality (.conjL data) (of_eq (empty_rename z r) (carry hz))
  let F := formulaCode (r w).castSucc (r n).castSucc (Fin.last l) (Fin.last l)
  have atScope (s : Fin l) : F.instantiate s = formulaCode (r w) (r n) s s := by
    simp only [F, Formula.instantiate, formulaCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (formulaCode_rename w n z z r).symm
    (of_eq (atScope (r z)) (.eqSubst F equal (of_eq (atScope (v 0)).symm (.conjR data))))

private def closureBoundPoint {m} (w count core result : Fin m) : Formula m :=
  (Formula.mem core w).imp
    ((SyntaxUnaryIterationSyntax.forallClosure w core count result).imp (below core result))

private theorem closureBoundPoint_rename {m l} (w count core result : Fin m) (r : Fin m → Fin l) :
    (closureBoundPoint w count core result).rename r = closureBoundPoint (r w) (r count) (r core) (r result) := by
  simp only [closureBoundPoint, Formula.rename, SyntaxUnaryIterationSyntax.forallClosure_rename, below_rename]

private def closureBoundProperty {m} (w count : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 2 (closureBoundPoint (old 2 w) (old 2 count) (slot 2 0) (slot 2 1))

private theorem closureBoundProperty_rename {m l} (w count : Fin m) (r : Fin m → Fin l) :
    (closureBoundProperty w count).rename r = closureBoundProperty (r w) (r count) := by
  simp only [closureBoundProperty, OriginalUniversalBlock.allMany_rename, closureBoundPoint_rename, lift_old, lift_slot]

private theorem closure_bound_at {m} {Γ : Context m} (w count core result : Fin m)
    (h : Derives Γ (closureBoundProperty w count)) (hm : Derives Γ (.mem core w))
    (closure : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure w core count result)) :
    Derives Γ (below core result) := by
  have point : Derives Γ (closureBoundPoint w count core result) :=
    of_eq (by simp only [closureBoundPoint_rename, assign_old, assign_slot]; rfl)
      (OriginalUniversalBlock.at_many 2 _ (SyntaxAtomSyntax.two core result) h)
  exact .impE (.impE point hm) closure

private theorem closure_bound_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w count next core result : Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (.mem count w)) (hs : Derives Γ (successor next count))
    (ih : Derives Γ (closureBoundProperty w count)) (hm : Derives Γ (.mem core w))
    (closure : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure w core next result)) :
    Derives Γ (below core result) := by
  refine eliminate_objects hZ 1 (fun r v =>
    (Formula.mem (v 0) (r w)).conj (SyntaxUnaryIterationSyntax.forallClosure (r w) (r core) (r count) (v 0)))
    (SyntaxUnaryIterationCore.exists_iteration hZ 9 w core count hw hm hc) (below core result) ?_
  intro l Δ r v hZ₁ carry prev
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have close₁ := of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ r) (carry closure)
  have node := SyntaxUnaryIterationLaws.successor_forward hZ₁ 9 (r w) (r core) (r count) (r next) (v 0) (r result)
    hw₁ (carry hm) (carry hc) (of_eq (successor_rename _ _ r) (carry hs)) (.conjR prev) close₁
  have nextW := SyntaxUnaryIterationCore.range hZ₁ 9 (r w) (r core) (r next) (r result) hw₁ (carry hm) close₁
  have bound := closure_bound_at (r w) (r count) (r core) (v 0)
    (of_eq (closureBoundProperty_rename _ _ r) (carry ih)) (carry hm) (.conjR prev)
  exact of_eq (below_rename _ _ r).symm
    (.disjR (NaturalArithmeticBounds.below_mem_trans hZ₁ _ _ _ _ hw₁ nextW bound
      (SyntaxLogicalFields.single_bound hZ₁ 9 (r w) (v 0) (r result) hw₁ node)))

/-- The unclosed core is at or below the accepted schema code in the
original internal order, for any internal number of parameter binders. -/
theorem closure_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w count core result : Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (.mem count w)) (hm : Derives Γ (.mem core w))
    (close : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure w core count result)) :
    Derives Γ (below core result) := by
  let matrix : Formula 2 := closureBoundProperty 0 1
  have eval {l : Nat} (params : Fin 1 → Fin l) (i : Fin l) :
      MinimalPredicates.pred matrix params i = closureBoundProperty (params 0) i := by
    change (closureBoundProperty 0 1).rename (Fin.lastCases i params) = _
    rw [closureBoundProperty_rename]
    rfl
  let params : Fin 1 → Fin m := fun _ => w
  have base : Derives Γ (OmegaInductionSyntax.base matrix params) := by
    simp only [OmegaInductionSyntax.base, eval, params, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.impI
    let Δ := Context.add (empty (Fin.last m)) (Context.image Formula.raise Γ)
    have hZ₁ : ZFContext.Evidence Δ := ZFContext.under hZ _
    have hw₁ : Derives Δ (omega w.castSucc) := of_eq (omega_rename _ Fin.castSucc) (under hw _)
    have hz : Derives Δ (empty (Fin.last m)) := .hyp (Or.inl rfl)
    apply OriginalUniversalBlock.intro_many 2
    let p := slot (m := m+1) 2 0
    let q := slot (m := m+1) 2 1
    let w₂ := old 2 w.castSucc
    let z := old 2 (Fin.last m)
    have hZ₂ := HornBinderRules.zf_many 2 hZ₁
    have hw₂ := of_eq (omega_rename _ (old 2)) (HornBinderRules.under_many 2 hw₁)
    have hz₂ := of_eq (empty_rename _ (old 2)) (HornBinderRules.under_many 2 hz)
    apply Derives.impI
    let A := Formula.mem p w₂
    have eq := SyntaxUnaryIterationLaws.zero_iff (ZFContext.add hZ₂ A) 9 w₂ p z q
      (add hw₂ A) (.hyp (Or.inl rfl)) (add hz₂ A)
    apply Derives.impI
    exact .disjL (eq_symm (.impE (add (.conjL eq) _) (.hyp (Or.inl rfl))))
  have step : Derives Γ (OmegaInductionSyntax.step matrix params w) := by
    simp only [OmegaInductionSyntax.step, eval, params, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.allI
    let r : Fin m → Fin (m+2) := old 2
    let k := slot (m := m) 2 0
    let s := slot (m := m) 2 1
    let W := r w
    have hw₁ := of_eq (omega_rename _ r) (HornBinderRules.under_many 2 hw)
    have hZ₁ := HornBinderRules.zf_many 2 hZ
    let A := Formula.mem k W
    let B := closureBoundProperty W k
    let C := successor s k
    apply Derives.impI
    apply Derives.impI
    apply Derives.impI
    let Δ := Context.add C (Context.add B (Context.add A (raisedContext 2 Γ)))
    have hZ₂ : ZFContext.Evidence Δ := ZFContext.add (ZFContext.add (ZFContext.add hZ₁ A) B) C
    have hw₂ : Derives Δ (omega W) := add (add (add hw₁ A) B) C
    have hk : Derives Δ A := .hyp (Or.inr (Or.inr (Or.inl rfl)))
    have hi : Derives Δ B := .hyp (Or.inr (Or.inl rfl))
    have hs : Derives Δ C := .hyp (Or.inl rfl)
    apply OriginalUniversalBlock.intro_many 2
    let t : Fin (m+2) → Fin (m+2+2) := old 2
    let p := slot (m := m+2) 2 0
    let q := slot (m := m+2) 2 1
    let D := Formula.mem p (t W)
    let E := SyntaxUnaryIterationSyntax.forallClosure (t W) p (t s) q
    apply Derives.impI
    apply Derives.impI
    exact closure_bound_successor (ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2 hZ₂) D) E)
      (t W) (t k) (t s) p q
      (add (add (of_eq (omega_rename _ t) (HornBinderRules.under_many 2 hw₂)) D) E)
      (add (add (HornBinderRules.under_many 2 hk) D) E)
      (add (add (of_eq (successor_rename _ _ t) (HornBinderRules.under_many 2 hs)) D) E)
      (add (add (of_eq (closureBoundProperty_rename _ _ t) (HornBinderRules.under_many 2 hi)) D) E)
      (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))
  have all := ZFArithmetic.induction hZ matrix params w hw base step
  have stepAt : Derives Γ ((Formula.mem count w).imp (closureBoundProperty w count)) := by
    have instantiated := Derives.allE count all
    simpa only [OmegaInductionSyntax.holds, eval, params, ReplacementPredicates.paramsUp,
      Formula.instantiate, Formula.rename, closureBoundProperty_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using instantiated
  exact closure_bound_at w count core result (.impE stepAt hc) hm close

/-- Use the exact internal parameter count, source body, renamed matrices and
unclosed shell from the checked schema row. The supplied sentence is the
tag-9 closure of this same shell. -/
theorem with_schema_program {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (collection : Bool) (w c n : Fin m)
    (row : Derives Γ (OriginalAxiomCodeTest.schemaBranch collection w c n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (count raw zero x y shell : Fin l)
      (scopes : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem count (r w)) →
      Derives Δ (empty zero) →
      Derives Δ (SchemaIndexSyntax.chain count scopes) →
      Derives Δ (SchemaAxiomCompilation.compiledMatrix
        (SchemaAxiomCompilation.firstSite collection) (r w) count zero raw x scopes) →
      Derives Δ (if collection then SchemaAxiomCompilation.compiledMatrix 2 (r w) count zero raw y scopes
        else .equal y x) →
      Derives Δ (.mem shell (r w)) →
      Derives Δ (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram collection) (r w)
        (fun i => if i.val = 0 then x else y) shell) →
      Derives Δ (SyntaxUnaryIterationSyntax.forallClosure (r w) shell count (r n)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 8
    (fun r v => OriginalAxiomCodeTest.schemaMatrix collection (r w) (r c) (r n) v) row out ?_
  intro l Δ r fields hZ₁ carry matrix
  let scope : Fin 4 → Fin l := fun i => fields (Fin.natAdd 3 i).castSucc
  let count := fields 0
  let raw := fields 1
  let zero := fields 2
  have result : Derives Δ (SchemaAxiomCompilation.schemaResult collection (r w) count zero raw (r n) scope) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR matrix)))))
  have countW : Derives Δ (.mem count (r w)) := .conjL matrix
  have atZero : Derives Δ (empty zero) := .conjL (.conjR matrix)
  have chain : Derives Δ (SchemaIndexSyntax.chain count scope) := .conjL (.conjR (.conjR matrix))
  refine eliminate_objects hZ₁ 2 (fun s v =>
    (SchemaAxiomCompilation.compiledMatrix (SchemaAxiomCompilation.firstSite collection)
      (s (r w)) (s count) (s zero) (s raw) (v 0) (s ∘ scope)).conj
    ((if collection then SchemaAxiomCompilation.compiledMatrix 2
      (s (r w)) (s count) (s zero) (s raw) (v 1) (s ∘ scope) else .equal (v 1) (v 0)).conj
      (SchemaAxiomAssembly.assembled collection (s (r w)) (s count)
        (fun i => if i.val = 0 then v 0 else v 1) (s (r n))))) result (out.rename r) ?_
  intro l₁ Δ₁ s pieces hZ₂ lift shell
  let coreArgs : Fin 3 → Fin l₁ := fun i => if i.val = 0 then pieces 0 else pieces 1
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects hZ₂ 1 (fun t v => (Formula.mem (v 0) (t (s (r w)))).conj
    ((HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram collection) (t (s (r w)))
      (t ∘ coreArgs) (v 0)).conj
      (SyntaxUnaryIterationSyntax.forallClosure (t (s (r w))) (v 0) (t (s count)) (t (s (r n))))))
    (.conjR (.conjR shell)) (out.rename (s ∘ r)) ?_
  intro l₂ Δ₂ t core hZ₃ move hCore
  let ρ := t ∘ s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename ρ) :=
    of_eq (by simp only [rename_comp]; rfl) (move (lift (carry hF)))
  have hx := of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ t) (move (.conjL shell))
  have hy : Derives Δ₂ (if collection then SchemaAxiomCompilation.compiledMatrix 2
      (ρ w) (t (s count)) (t (s zero)) (t (s raw)) (t (pieces 1)) (t ∘ s ∘ scope)
      else .equal (t (pieces 1)) (t (pieces 0))) := by
    cases collection <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, SchemaAxiomCompilation.compiledMatrix_rename,
        Formula.rename, ρ, Function.comp_def] using move (.conjL (.conjR shell))
  refine of_eq (rename_comp out (s ∘ r) t).symm ?_
  exact use ρ (t (s count)) (t (s raw)) (t (s zero)) (t (pieces 0)) (t (pieces 1)) (core 0)
    (t ∘ s ∘ scope) hZ₃ pass
    (move (lift countW))
    (of_eq (by simp only [empty_rename]) (move (lift atZero)))
    (of_eq (by simp only [SchemaIndexSyntax.chain_rename]; rfl) (move (lift chain)))
    hx hy (.conjL hCore)
    (of_eq (congrArg (fun args => HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram collection)
      (ρ w) args (core 0)) (by
        funext i
        change t (if i.val = 0 then pieces 0 else pieces 1) = _
        by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte])) (.conjL (.conjR hCore)))
    (.conjR (.conjR hCore))

/-- From either real schema row, compile its first pure matrix at the recorded
internal bound scope. The continuation retains the shell of the same row. -/
theorem with_forced_schema_matrix {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (collection : Bool) (w z f j c n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (row : Derives Γ (OriginalAxiomCodeTest.schemaBranch collection w c n)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (count raw zero x y shell F : Fin l)
      (scopes : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (.mem count (r w)) →
      Derives Δ (empty zero) →
      Derives Δ (SchemaIndexSyntax.chain count scopes) →
      Derives Δ (SchemaAxiomCompilation.compiledMatrix
        (SchemaAxiomCompilation.firstSite collection) (r w) count zero raw x scopes) →
      Derives Δ (if collection then SchemaAxiomCompilation.compiledMatrix 2 (r w) count zero raw y scopes
        else .equal y x) →
      Derives Δ (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram collection) (r w)
        (fun i => if i.val = 0 then x else y) shell) →
      Derives Δ (SyntaxUnaryIterationSyntax.forallClosure (r w) shell count (r n)) →
      Derives Δ (below x (r n)) →
      Derives Δ (below y (r n)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j)
        (targetScope (SchemaAxiomCompilation.firstSite collection) scopes) x F) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_schema_program hZ collection w c n row out ?_
  intro l Δ r count raw zero x y shell scopes hZ₁ carry countW atZero chain first second shellW graph closure
  let site := SchemaAxiomCompilation.firstSite collection
  let a := targetScope site scopes
  have ht := SchemaAxiomCompilation.compiled_target_type site (r w) count zero raw x scopes first
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have xW := Derives.conjL (FormulaCodeProperties.guards (r w) x a zero ht)
  have yW : Derives Δ (.mem y (r w)) := by
    cases collection
    · exact mem_subst (eq_symm second) xW
    · exact .conjL (FormulaCodeProperties.guards _ _ _ _
        (SchemaAxiomCompilation.compiled_target_type 2 (r w) count zero raw y scopes second))
  let inputs : Fin 3 → Fin l := fun i => if i.val = 0 then x else y
  have naturalInputs : Derives Δ (HornExprSyntax.environmentNat 3 (r w) inputs) :=
    .conjI xW (.conjI yW (.conjI yW (.impI (.hyp (Or.inl rfl)))))
  have inRoot := closure_bound hZ₁ (r w) count shell (r n) hw₁ countW shellW closure
  have nW := SyntaxUnaryIterationCore.range hZ₁ 9 (r w) shell count (r n) hw₁ shellW closure
  have inParent (i : Fin 3) (occurs : i ∈ (SchemaAxiomAssembly.coreProgram collection).variables) :
      Derives Δ (below (inputs i) (r n)) :=
    NaturalOrderBasic.transitive hZ₁ (r w) (inputs i) shell (r n) hw₁ nW
      (HornExprBounds.variable_bound hZ₁ (SchemaAxiomAssembly.coreProgram collection) i occurs
        (r w) shell inputs hw₁ naturalInputs graph) inRoot
  have bodyBound : Derives Δ (below x (r n)) := inParent 0 (by cases collection <;> decide)
  have secondBound : Derives Δ (below y (r n)) := by
    cases collection
    · exact NaturalOrderBasic.transitive hZ₁ (r w) y x (r n) hw₁ nW (.disjL second) bodyBound
    · exact inParent 1 (by decide)
  have hz₁ := of_eq (empty_rename z r) (carry hz)
  have equal := OmegaUniversal.empty_unique zero (r z) (ZFContext.arithmetic hZ₁).base.extensionality atZero hz₁
  have typed := FormulaCodeTransport.code_free (r w) x a zero (r z) equal ht
  have produced := ForcingCodeTotal.total hZ₁ R H (r w) (r z) (r f) (r j) a x
    hw₁ hz₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ f r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ j r) (carry hj)) typed
  refine eliminate_objects hZ₁ 1 (fun s v => ForcingCodeRecursion.compiled R H
    (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s a) (s x) (v 0)) produced (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move compiled
  let ρ := s ∘ r
  have pass {J : Formula m} (hJ : Derives Γ J) : Derives Δ₁ (J.rename ρ) :=
    of_eq (rename_comp J r s) (move (carry hJ))
  have second₁ : Derives Δ₁ (if collection then SchemaAxiomCompilation.compiledMatrix 2
      (ρ w) (s count) (s zero) (s raw) (s y) (s ∘ scopes) else .equal (s y) (s x)) := by
    cases collection <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, SchemaAxiomCompilation.compiledMatrix_rename,
        Formula.rename, ρ, Function.comp_def] using move second
  have root := use ρ (s count) (s raw) (s zero) (s x) (s y) (s shell) (v 0) (s ∘ scopes) hZ₂ pass
    (move countW) (of_eq (empty_rename _ s) (move atZero))
    (of_eq (SchemaIndexSyntax.chain_rename _ _ s) (move chain))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ s) (move first)) second₁
    (of_eq (by simp only [HornExprSyntax.graph_rename, apply_ite]; rfl) (move graph))
    (of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ s) (move closure))
    (of_eq (below_rename _ _ s) (move bodyBound))
    (of_eq (below_rename _ _ s) (move secondBound))
    (by
      change Derives Δ₁ (ForcingCodeRecursion.compiled R H (s (r w)) (s (r z)) (s (r f)) (s (r j))
        (targetScope site (fun i => s (scopes i))) (s x) (v 0))
      rw [targetScope_map]
      exact compiled)
  exact of_eq (rename_comp out r s).symm root

/-- Open the site-2 forcing output for the true `schema` callback of
`target_theory_leaf_from_remaining_rows`, retaining the site-1 output. -/
theorem with_forced_collection_second_matrix {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j count zero raw x y F : Fin m)
    (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (atZero : Derives Γ (empty zero))
    (second : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count zero raw y scopes))
    (atMatrix : Derives Γ (ForcingCodeRecursion.compiled R H w z f j (targetScope 1 scopes) x F))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (s : Fin m → Fin l) (G : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename s)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (s w) (s z) (s f) (s j)
        (targetScope 1 (s ∘ scopes)) (s x) (s F)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (s w) (s z) (s f) (s j)
        (targetScope 2 (s ∘ scopes)) (s y) G) →
      Derives Δ (out.rename s)) : Derives Γ out := by
  let a := targetScope 2 scopes
  have ht := SchemaAxiomCompilation.compiled_target_type 2 w count zero raw y scopes second
  have equal := OmegaUniversal.empty_unique zero z
    (ZFContext.arithmetic hZ).base.extensionality atZero hz
  have typed := FormulaCodeTransport.code_free w y a zero z equal ht
  have produced := ForcingCodeTotal.total hZ R H w z f j a y hw hz hf hj typed
  refine eliminate_objects hZ 1 (fun s v => ForcingCodeRecursion.compiled R H
    (s w) (s z) (s f) (s j) (s a) (s y) (v 0)) produced out ?_
  intro l Δ s v hZ₁ carry atSecond
  exact use s (v 0) hZ₁ carry
    (by
      rw [targetScope_map]
      exact of_eq (ForcingCodeRecursion.compiled_rename R H w z f j (targetScope 1 scopes) x F s)
        (carry atMatrix))
    (by rw [targetScope_map]; exact atSecond)

/-- Read the schema matrix and the accepted formula in a single original
forcing compiler history. The matrix's bound is supplied by the schema
program and its internal parameter closure. -/
theorem schema_matrix_reads {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j g d a x n F Q : Fin m)
    (hw : Derives Γ (omega w)) (hd : Derives Γ (.mem d w))
    (hn : Derives Γ (.mem n d)) (hx : Derives Γ (below x n))
    (history : Derives Γ (ForcingCodeRecursion.graph R H w z f j g d))
    (matrix : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x F))
    (parent : Derives Γ (ForcingCodeRecursion.compiled R H w z f j z n Q)) :
    Derives Γ ((ForcingCodeStep.read w g n z f Q).conj (ForcingCodeStep.read w g x a f F)) := by
  have ordinal := NaturalOrderBasic.ordinal hZ w d hw hd
  have inDomain := NaturalArithmeticBounds.below_mem_trans hZ w x n d hw hd hx hn
  exact .conjI
    (ForcingCodeRecursion.compiled_to_read hZ R H w z f j g d z n Q ordinal hn history parent)
    (ForcingCodeRecursion.compiled_to_read hZ R H w z f j g d a x F ordinal inDomain history matrix)

/-- A checked formula already closed at both scopes is unchanged by the
actual reifier. Both empty image lists are aligned to the original index
identity before applying formula identity on arbitrary internal codes. -/
theorem reified_at_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z n N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (reified : Derives Γ (ForcingOpenCode.reified w z z n N)) : Derives Γ (.equal N n) := by
  refine eliminate_objects hZ 4 (fun r v =>
    (SyntaxVariableTableSyntax.identity false (r w) (r z) (r z) (v 0)).conj
    ((SyntaxVariableTableSyntax.identity true (r w) (r z) (r z) (v 1)).conj
      ((SyntaxMixedImageCodeSyntax.encodings (r w) (v 0) (v 1) (r z) (r z) (r z) (r z) (v 2) (v 3)).conj
        (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (v 2) (v 3) (r z) (r z) (r z) (r z) (r n) (r N)))))
    (.conjR reified) (.equal N n) ?_
  intro l Δ r v hZ₁ carry data
  let W := r w
  let Z := r z
  let R := v 2
  let S := v 3
  let out : Formula l := .equal (r N) (r n)
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have hz₁ := of_eq (empty_rename z r) (carry hz)
  have lists := SyntaxMixedImageCodePairs.term_lists W (v 0) (v 1) Z Z Z Z R S (.conjL (.conjR (.conjR data)))
  have hsub := Derives.conjR (.conjR (.conjR data))
  have hzW := OmegaStructureAlgebra.zero_member W Z (ZFContext.arithmetic hZ₁).base.extensionality hw₁ hz₁
  refine eliminate_objects hZ₁ 1 (fun s u => SyntaxIdentityMapSyntax.identityCode (s W) (s Z) (u 0))
    (SyntaxIdentityCode.exists_code hZ₁ W Z hw₁ hzW) out ?_
  intro l₁ Δ₁ s u hZ₂ move idCode
  let I := u 0
  have hw₂ := of_eq (omega_rename W s) (move hw₁)
  have code := SyntaxIdentityCode.map_code (s W) (s Z) I idCode
  refine eliminate_objects hZ₂ 2 (fun t env => IndexTermImageCodeSyntax.environment
    (t (s W)) (t I) (t I) (env 0) (env 1) (t (s Z)) (t (s Z)) (t (s Z)) (t (s Z)))
    (IndexTermImageEnvironment.exists_environment hZ₂ (s W) I I (s Z) (s Z) (s Z) (s Z) hw₂ code code)
    (out.rename s) ?_
  intro l₂ Δ₂ t env hZ₃ next images
  let q := t ∘ s
  have pass {F : Formula l} (hF : Derives Δ F) : Derives Δ₂ (F.rename q) :=
    of_eq (rename_comp F s t) (next (move hF))
  have hw₃ := of_eq (omega_rename W q) (pass hw₁)
  have hz₃ := of_eq (empty_rename Z q) (pass hz₁)
  have id₃ := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ t) (next idCode)
  have actual := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ q) (pass lists)
  have expected := IndexTermImageCodeTyping.environment_lists (q W) (t I) (t I) (env 0) (env 1)
    (q Z) (q Z) (q Z) (q Z) images
  have len {L : Fin l₂} (h : Derives Δ₂ (SyntaxMixedImageCodeSyntax.termList (q W) (q Z) (q Z) (q Z) L)) :
      Derives Δ₂ (StructuralListLengthSyntax.hasLength (q W) L (q Z)) := .conjR (.conjL (.conjR (.conjR h)))
  have eqR := StructuralListCodeInduction.empty_point hZ₃ (q W) (q Z) (q R) (env 0)
    hw₃ hz₃ (len (.conjL actual)) (len (.conjL expected))
  have eqS := StructuralListCodeInduction.empty_point hZ₃ (q W) (q Z) (q S) (env 1)
    hw₃ hz₃ (len (.conjR actual)) (len (.conjR expected))
  have sub := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ q) (pass hsub)
  have moved := SyntaxMixedFormulaJudgmentSubst.subst_s (q W) (env 0) (q S) (q Z) (q Z) (q Z) (q Z)
    (q (r n)) (q (r N)) (env 1) eqS
    (SyntaxMixedFormulaJudgmentSubst.subst_r (q W) (q R) (q S) (q Z) (q Z) (q Z) (q Z)
      (q (r n)) (q (r N)) (env 0) eqR sub)
  have renamed := IndexFormulaRenameBridge.reverse hZ₃ (q W) (t I) (t I) (env 0) (env 1) (q Z) (q Z) (q Z) (q Z)
    (q (r n)) (q (r N)) hw₃ images moved
  exact eq_symm (SyntaxIdentityInduction.identity hZ₃ (q W) (t I) (t I) (q Z) (q Z)
    (q (r n)) (q (r N)) hw₃ id₃ id₃ renamed)

/-- Recover one actual compiler history containing both the original schema
formula and its matrix. Read exactly the two supplied compiler outputs,
using the original schema formula even when the parent query used reification. -/
theorem with_schema_matrix_reads {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a x n N F Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (bound : Derives Γ (below x n))
    (reified : Derives Γ (ForcingOpenCode.reified w z z n N))
    (parent : Derives Γ (ForcingCodeRecursion.compiled R H w z f j z N Q))
    (matrix : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x F))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (d g : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (.mem d (r w)) → Derives Δ (.mem (r n) d) →
      Derives Δ (ForcingCodeRecursion.graph R H (r w) (r z) (r f) (r j) g d) →
      Derives Δ (ForcingCodeStep.read (r w) g (r n) (r z) (r f) (r Q)) →
      Derives Δ (ForcingCodeStep.read (r w) g (r x) (r a) (r f) (r F)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have nW := Derives.conjL (FormulaCodeProperties.guards w n z z (.conjL reified))
  have eq := reified_at_zero hZ w z n N hw hz reified
  let code := ForcingCodeRecursion.compiled R H w.castSucc z.castSucc f.castSucc j.castSucc z.castSucc (Fin.last m) Q.castSucc
  have atCode (u : Fin m) : code.instantiate u = ForcingCodeRecursion.compiled R H w z f j z u Q := by
    simp only [code, Formula.instantiate, ForcingCodeRecursion.compiled_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have root := of_eq (atCode n) (.eqSubst code eq (of_eq (atCode N).symm parent))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (successor (v 0) (r n)))
    (.impE (OmegaSyntax.step_at w n (.conjL hw)) nW) out ?_
  intro l Δ r v hZ₁ carry next
  let d := v 0
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have dW := Derives.conjL next
  have dN := InsertLogic.new_member _ _ _ (.conjR next)
  have g := ForcingCodeRecursion.exists_graph hZ₁ R H (r w) (r z) (r f) (r j) d
    (NaturalOrderBasic.ordinal hZ₁ (r w) d hw₁ dW)
  refine eliminate_objects hZ₁ 1 (fun s y => ForcingCodeRecursion.graph R H
    (s (r w)) (s (r z)) (s (r f)) (s (r j)) (y 0) (s d)) g (out.rename r) ?_
  intro l₁ Δ₁ s y hZ₂ move history
  let ρ := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) : Derives Δ₁ (J.rename ρ) :=
    of_eq (rename_comp J r s) (move (carry h))
  have reads := schema_matrix_reads hZ₂ R H (ρ w) (ρ z) (ρ f) (ρ j) (y 0) (s d)
    (ρ a) (ρ x) (ρ n) (ρ F) (ρ Q) (of_eq (omega_rename w ρ) (pass hw)) (move dW) (move dN)
    (of_eq (below_rename x n ρ) (pass bound)) history
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ ρ) (pass matrix))
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ ρ) (pass root))
  exact of_eq (rename_comp out r s).symm
    (use ρ (s d) (y 0) hZ₂ pass (move dW) (move dN) history (.conjL reads) (.conjR reads))

/-- The actual collection formula and its two matrix outputs on one
original compiler graph, at the two scopes specified by the schema. -/
structure CollectionReads {k m} (Γ : Context m) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n parent a x F b y : Fin m) where
  secondForced : Fin m
  limit : Fin m
  graph : Fin m
  natural : Derives Γ (.mem limit w)
  inRange : Derives Γ (.mem n limit)
  history : Derives Γ (ForcingCodeRecursion.graph R H w z f j graph limit)
  secondCompiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j b y secondForced)
  parentRead : Derives Γ (ForcingCodeStep.read w graph n z f parent)
  firstRead : Derives Γ (ForcingCodeStep.read w graph x a f F)
  secondRead : Derives Γ (ForcingCodeStep.read w graph y b f secondForced)

theorem with_collection_reads {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j n N parent count zero raw x y F : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j)) (atZero : Derives Γ (empty zero))
    (bx : Derives Γ (below x n)) (by₁ : Derives Γ (below y n)) (reified : Derives Γ (ForcingOpenCode.reified w z z n N))
    (atParent : Derives Γ (ForcingCodeRecursion.compiled R H w z f j z N parent))
    (first : Derives Γ (ForcingCodeRecursion.compiled R H w z f j (targetScope 1 scopes) x F))
    (second : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count zero raw y scopes))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      CollectionReads Δ R H (r w) (r z) (r f) (r j) (r n) (r parent) (targetScope 1 (r ∘ scopes))
        (r x) (r F) (targetScope 2 (r ∘ scopes)) (r y) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_forced_collection_second_matrix hZ R H w z f j count zero raw x y F scopes hw hz hf hj atZero second first out ?_
  intro l Δ r G zf move first₁ second₁
  refine with_schema_matrix_reads zf R H (r w) (r z) (r f) (r j) (targetScope 1 (r ∘ scopes)) (r x)
    (r n) (r N) (r F) (r parent) (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (below_rename _ _ r) (move bx)) (of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ r) (move reified))
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move atParent)) first₁ (out.rename r) ?_
  intro k₁ Ξ s d g zf₁ up natural rootBound history parentRead firstRead
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (up (move h))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have yBound := NaturalArithmeticBounds.below_mem_trans zf₁ (e w) (e y) (e n) d hω natural
    (of_eq (below_rename _ _ e) (pass by₁)) rootBound
  have second₂ := of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ s) (up second₁)
  have secondRead := ForcingCodeRecursion.compiled_to_read zf₁ R H (e w) (e z) (e f) (e j) g d _ (e y) (s G)
    (NaturalOrderBasic.ordinal zf₁ (e w) d hω natural) yBound history second₂
  have scope (i : Fin 3) : targetScope i (e ∘ scopes) = s (targetScope i (r ∘ scopes)) :=
    targetScope_map i (r ∘ scopes) s
  refine of_eq (rename_comp out r s).symm (use e zf₁ pass ⟨s G, d, g, natural, rootBound, history, ?_, parentRead, ?_, ?_⟩)
  · rw [scope 2]; exact second₂
  · rw [scope 1]; exact firstRead
  · rw [scope 2]; exact secondRead

def preimage {m} (w b n : Fin m) : Formula m :=
  .ex (compiled w.castSucc (Fin.last m) b.castSucc n.castSucc)

private theorem preimage_rename {m l} (w b n : Fin m) (r : Fin m → Fin l) :
    (preimage w b n).rename r = preimage (r w) (r b) (r n) := by
  simp only [preimage, Formula.rename, compiled_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem intro_preimage {m} {Γ : Context m} (w b n p : Fin m)
    (h : Derives Γ (compiled w p b n)) : Derives Γ (preimage w b n) := by
  apply Derives.exI p
  exact of_eq (by simp only [Formula.instantiate, compiled_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h

private theorem bound_branch {m} {Γ : Context m} (w b z x : Fin m)
    (hz : Derives Γ (empty z)) (hx : Derives Γ (SyntaxTermSyntax.term w b z x)) :
    Derives Γ (SyntaxTermSyntax.branch true w b x) := by
  apply Derives.disjE (.conjR hx)
  · exact .hyp (Or.inl rfl)
  · let E := SyntaxTermSyntax.branch false w z x
    apply Derives.exE (p := SyntaxTermSyntax.branchWitness false w z x) (.hyp (Or.inl rfl))
    have zero := of_eq (empty_rename z Fin.castSucc) (under (add hz E) (SyntaxTermSyntax.branchWitness false w z x))
    exact .botE (.impE (empty_at z.castSucc (Fin.last m) zero) (.conjL (.hyp (Or.inl rfl))))

private theorem scalar_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool)
    (w z b n : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem n w)) (p : Derives Γ (SyntaxAtomSyntax.nullary truth w b z n)) :
    Derives Γ (preimage w b n) :=
  intro_preimage w b n n (ProjectCompilerCompleteIntro.of_cases hZ w n b n z hw hn (.conjL (.conjL p)) hn hz
    (ProjectCompilerCaseIntro.constant_cases truth codeMatrix (parameters w) w b z n n
      (.conjI (.conjR p) (.eqRefl n))))

private theorem atomic_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem n w)) (atoms : Derives Γ (SyntaxAtomSyntax.atomic w b z n)) :
    Derives Γ (preimage w b n) := by
  let out := preimage w b n
  apply Derives.disjE atoms
  · let E := (SyntaxAtomSyntax.nullary false w b z n).disj (SyntaxAtomSyntax.nullary true w b z n)
    apply Derives.disjE (.hyp (Or.inl rfl) : Derives (Context.add E Γ) E)
    · exact scalar_preimage (ZFContext.add (ZFContext.add hZ E) _) false w z b n
        (add (add hw E) _) (add (add hz E) _) (add (add hn E) _) (.hyp (Or.inl rfl))
    · exact scalar_preimage (ZFContext.add (ZFContext.add hZ E) _) true w z b n
        (add (add hw E) _) (add (add hz E) _) (add (add hn E) _) (.hyp (Or.inl rfl))
  · let E := (SyntaxAtomSyntax.membership w b z n).disj (SyntaxAtomSyntax.equality w b z n)
    apply Derives.disjE (.hyp (Or.inl rfl) : Derives (Context.add E Γ) E)
    · let M := SyntaxAtomSyntax.membership w b z n
      let Δ := Context.add M (Context.add E Γ)
      have h0 : Derives Δ M := .hyp (Or.inl rfl)
      have mono {p : Formula m} (h : Derives Γ p) : Derives Δ p := add (add h E) M
      refine eliminate_objects (ZFContext.add (ZFContext.add hZ E) M) 3 (fun r v =>
        SyntaxAtomSyntax.memberAt (r w) (r b) (r z) (v 0) (v 1) (v 2) (r n)) (.conjR h0) out ?_
      intro l Θ r v hZ1 lift row
      have hw1 := of_eq (omega_rename w r) (lift (mono hw))
      have hz1 := of_eq (empty_rename z r) (lift (mono hz))
      have hn1 := lift (mono hn)
      have types := Derives.conjR (.conjL row)
      have hb := Derives.conjL (.conjL (.conjL types))
      let pair := SyntaxAtomSyntax.two (v 1) (v 2)
      have term_range (x : Fin l) (ht : Derives Θ (SyntaxTermSyntax.term (r w) (r b) (r z) x)) :
          Derives Θ (.mem x (r w)) :=
        SyntaxTermBranches.range hZ1 true (r w) (r b) x hw1 (bound_branch _ _ _ _ hz1 ht)
      have inputs : Derives Θ (SyntaxForestSyntax.inputs 2 (r w) pair) :=
        .conjI (term_range (v 1) (.conjL types)) (.conjI (term_range (v 2) (.conjR types)) (.eqRefl (r w)))
      refine eliminate_objects hZ1 1 (fun s y =>
        (Formula.mem (y 0) (s (r w))).conj
          (SyntaxNodeSyntax.constructor 2 2 (s (r w)) (s ∘ pair) (y 0)))
        (SyntaxConstructors.exists_constructor hZ1 2 2 (r w) pair hw1 inputs) (out.rename r) ?_
      intro l1 Ξ s y hZ2 move node
      have w2 := of_eq (omega_rename (r w) s) (move hw1)
      have z2 := of_eq (empty_rename (r z) s) (move hz1)
      have t := of_eq (SyntaxAtomSyntax.memberAt_rename (r w) (r b) (r z) (v 0) (v 1) (v 2) (r n) s) (move row)
      have source : Derives Ξ (ProjectAtomicSyntax.sourceAt 0 (s (r w)) (s (r b)) (s (v 1)) (s (v 2)) (y 0)) :=
        .conjI (move hb) (.conjI (bound_branch _ _ _ _ z2 (.conjL (.conjR (.conjL t))))
          (.conjI (bound_branch _ _ _ _ z2 (.conjR (.conjR (.conjL t)))) (.conjR node)))
      have target : Derives Ξ (ProjectAtomicSyntax.memberResult (s (r w)) (s (v 1)) (s (v 2)) (s (r n))) := by
        apply Derives.exI (s (v 0))
        simpa only [Formula.instantiate, Formula.rename, SyntaxAtomSyntax.zeroScalar_rename, SyntaxAtomSyntax.memberCode_rename,
          Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI (.conjL (.conjL t)) (.conjR t)
      have case0 := ProjectCompilerCaseIntro.atomic_case 0 (s (r w)) (s (r b)) (s (r z))
        (s (v 1)) (s (v 2)) (y 0) (s (r n)) (.conjI source target)
      have comp := ProjectCompilerCompleteIntro.of_cases hZ2 (s (r w)) (y 0) (s (r b)) (s (r n)) (s (r z))
        w2 (.conjL node) (move hb) (move hn1) z2
        (ProjectCompilerCaseIntro.atomic_cases 0 codeMatrix (parameters (s (r w))) _ _ _ _ _ case0)
      exact of_eq (by simp only [out, preimage_rename]) (intro_preimage _ _ _ _ comp)
    · let M := SyntaxAtomSyntax.equality w b z n
      let Δ := Context.add M (Context.add E Γ)
      have h0 : Derives Δ M := .hyp (Or.inl rfl)
      have mono {p : Formula m} (h : Derives Γ p) : Derives Δ p := add (add h E) M
      refine eliminate_objects (ZFContext.add (ZFContext.add hZ E) M) 2 (fun r v =>
        SyntaxAtomSyntax.equalAt (r w) (r b) (r z) (v 0) (v 1) (r n)) (.conjR h0) out ?_
      intro l Θ r v hZ1 lift row
      have w1 := of_eq (omega_rename w r) (lift (mono hw))
      have z1 := of_eq (empty_rename z r) (lift (mono hz))
      have hb := Derives.conjL (.conjL (.conjL (.conjL row)))
      have src : Derives Θ (ProjectAtomicSyntax.sourceAt 1 (r w) (r b) (v 0) (v 1) (r n)) :=
        .conjI hb (.conjI (bound_branch _ _ _ _ z1 (.conjL (.conjL row)))
          (.conjI (bound_branch _ _ _ _ z1 (.conjR (.conjL row))) (.conjR row)))
      have eqCase := ProjectCompilerCaseIntro.atomic_case 1 (r w) (r b) (r z) (v 0) (v 1) (r n) (r n)
        (.conjI src (.conjR row))
      have comp := ProjectCompilerCompleteIntro.of_cases hZ1 (r w) (r n) (r b) (r n) (r z)
        w1 (lift (mono hn)) hb (lift (mono hn)) z1
        (ProjectCompilerCaseIntro.atomic_cases 1 codeMatrix (parameters (r w)) _ _ _ _ _ eqCase)
      exact of_eq (preimage_rename w b n r).symm (intro_preimage _ _ _ _ comp)

private def correct {m} (w z n : Fin m) : Formula m :=
  .all ((formulaCode w.castSucc n.castSucc (Fin.last m) z.castSucc).imp
    (preimage w.castSucc (Fin.last m) n.castSucc))

private theorem correct_rename {m l} (w z n : Fin m) (r : Fin m → Fin l) :
    (correct w z n).rename r = correct (r w) (r z) (r n) := by
  simp only [correct, Formula.rename, formulaCode_rename, preimage_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private def below {m} (w z n : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) n.castSucc).imp (correct w.castSucc z.castSucc (Fin.last m)))

private theorem below_rename {m l} (w z n : Fin m) (r : Fin m → Fin l) :
    (below w z n).rename r = below (r w) (r z) (r n) := by
  simp only [below, Formula.rename, correct_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem at_scope {m} {Γ : Context m} (w z b n : Fin m)
    (hc : Derives Γ (correct w z n)) (ht : Derives Γ (formulaCode w n b z)) :
    Derives Γ (preimage w b n) := by
  have hs := Derives.allE b hc
  have hi : Derives Γ ((formulaCode w n b z).imp (preimage w b n)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, formulaCode_rename,
      preimage_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hs
  exact .impE hi ht

private theorem child_at {m} {Γ : Context m} (w z b n x : Fin m)
    (ih : Derives Γ (below w z n)) (hx : Derives Γ (.mem x n)) (ht : Derives Γ (formulaCode w x b z)) :
    Derives Γ (preimage w b x) := by
  have curr : Derives Γ ((Formula.mem x n).imp (correct w z x)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, correct_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE x ih)
  exact at_scope w z b x (.impE curr hx) ht

private theorem query {m} {Γ : Context m} (w n p b x : Fin m)
    (member : Derives Γ (.mem p n)) (comp : Derives Γ (compiled w p b x)) :
    Derives Γ (ProjectCompilerCaseSyntax.queried codeMatrix (parameters w) n p b x) :=
  .conjI member (of_eq (codeMatrix_at _ _ _ _).symm comp)

private theorem single_at_depth {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (supported : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w z b d n x : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem n w)) (hb : Derives Γ (.mem b w))
    (ctor : Derives Γ (SyntaxLogicalSyntax.singleCode tag w x n))
    (scope : Derives Γ (if advance then successor d b else Formula.equal d b))
    (child : Derives Γ (preimage w d x)) : Derives Γ (preimage w b n) := by
  let out := preimage w b n
  refine eliminate_objects hZ 1 (fun r v => compiled (r w) (v 0) (r d) (r x))
    child out ?_
  intro l Δ r v hZ1 lift comp
  let raw := v 0
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hraw := Derives.conjL (ProjectCompilerCodeProperties.guards (r w) raw (r d) (r x) comp)
  refine eliminate_objects hZ1 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (SyntaxLogicalSyntax.singleCode tag (s (r w)) (s raw) (u 0)))
    (SyntaxConstructors.exists_constructor hZ1 1 tag (r w) (fun _ => raw) hw1 (.conjI hraw (.eqRefl (r w))))
    (out.rename r) ?_
  intro k Θ s u hZ2 move parent
  let e := s ∘ r
  let code := u 0
  have carry {p : Formula m} (hp : Derives Γ p) : Derives Θ (p.rename e) :=
    of_eq (rename_comp p r s) (move (lift hp))
  have hw2 := of_eq (omega_rename w e) (carry hw)
  have hz2 := of_eq (empty_rename z e) (carry hz)
  have actual := of_eq (compiled_rename _ _ _ _ s) (move comp)
  have member := SyntaxConstructors.child_member hZ2 1 tag (e w) (fun _ => s raw) code 0 hw2 (.conjR parent)
  have checked : Derives Θ (ProjectCompilerCaseSyntax.check advance codeMatrix (parameters (e w))
      code (s raw) (e b) (e x)) := by
    cases advance
    · have same : Derives Θ (.equal (e d) (e b)) := carry scope
      exact query _ _ _ _ _ member (ProjectCompilerCodeTransport.code_bound _ _ _ _ _ same actual)
    · have hs : Derives Θ (successor (e d) (e b)) := of_eq (successor_rename d b e) (carry scope)
      have qr := query (e w) code (s raw) (e d) (e x) member actual
      change Derives Θ (ProjectCompilerCaseSyntax.advanced codeMatrix (parameters (e w)) code (s raw) (e b) (e x))
      apply Derives.exI (e d)
      exact of_eq (by simp only [Formula.instantiate, Formula.rename, successor_rename,
        ProjectCompilerCaseSyntax.queried_rename, ProjectCompilerRecursiveSyntax.parameters_map,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hs qr)
  have target := of_eq (SyntaxLogicalSyntax.singleCode_rename tag w x n e) (carry ctor)
  have encoded := ProjectCompilerCaseIntro.single_case tag advance codeMatrix (parameters (e w))
    (e w) (e b) code (e n) (s raw) (e x) (.conjI (.conjR parent) (.conjI checked target))
  have hc := ProjectCompilerCompleteIntro.of_cases hZ2 (e w) code (e b) (e n) (e z)
    hw2 (.conjL parent) (carry hb) (carry hn) hz2
    (ProjectCompilerCompleteConstructors.single_cases tag advance supported _ _ _ _ _ encoded)
  exact of_eq (by simp only [out, preimage_rename, e, Function.comp_apply]) (intro_preimage _ _ _ _ hc)

private theorem single_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (supported : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w z b n : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem n w)) (ih : Derives Γ (below w z n))
    (row : Derives Γ (FormulaCodeRecursiveSyntax.singleCase tag advance w b z n)) :
    Derives Γ (preimage w b n) := by
  let out := preimage w b n
  refine eliminate_objects hZ 1 (fun r v => FormulaCodeRecursiveSyntax.singleFields tag advance
    (r w) (r b) (r z) (v 0) (r n)) (.conjR row) out ?_
  intro l Δ r v hZ1 lift data
  let x := v 0
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hb1 := lift (.conjL (.conjL row))
  have ih1 := of_eq (below_rename w z n r) (lift ih)
  have node := Derives.conjL data
  have member := Derives.conjL (.conjR data)
  apply of_eq (preimage_rename w b n r).symm
  cases advance
  · exact single_at_depth hZ1 tag false supported (r w) (r z) (r b) (r b) (r n) x hw1 hz1 (lift hn) hb1 node
      (.eqRefl _) (child_at _ _ _ _ _ ih1 member (.conjR (.conjR data)))
  · refine eliminate_objects hZ1 1 (fun s u =>
      (successor (u 0) (s (r b))).conj (formulaCode (s (r w)) (s x) (u 0) (s (r z))))
      (Derives.conjR (.conjR data)) (preimage (r w) (r b) (r n)) ?_
    intro k Θ s u hZ2 move depths
    have hChild := child_at (s (r w)) (s (r z)) (u 0) (s (r n)) (s x)
      (of_eq (below_rename _ _ _ s) (move ih1)) (move member) (.conjR depths)
    exact of_eq (preimage_rename (r w) (r b) (r n) s).symm
      (single_at_depth hZ2 tag true supported (s (r w)) (s (r z)) (s (r b)) (u 0) (s (r n)) (s x)
        (of_eq (omega_rename _ s) (move hw1)) (of_eq (empty_rename _ s) (move hz1))
        (move (lift hn)) (move hb1) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move node))
        (.conjL depths) hChild)

private theorem binary_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w z b n : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem n w)) (ih : Derives Γ (below w z n))
    (row : Derives Γ (FormulaCodeRecursiveSyntax.binaryCase kind w b z n)) :
    Derives Γ (preimage w b n) := by
  let out := preimage w b n
  refine eliminate_objects hZ 2 (fun r v => FormulaCodeRecursiveSyntax.binaryFields kind
    (r w) (r b) (r z) (v 0) (v 1) (r n)) (.conjR row) out ?_
  intro l Δ r v hZ1 lift data
  have ih1 := of_eq (below_rename w z n r) (lift ih)
  have types := Derives.conjR (.conjR (.conjR data))
  have pre₁ := child_at (r w) (r z) (r b) (r n) (v 0) ih1 (.conjL (.conjR data)) (.conjL types)
  have pre₂ := child_at (r w) (r z) (r b) (r n) (v 1) ih1 (.conjL (.conjR (.conjR data))) (.conjR types)
  refine eliminate_objects hZ1 1 (fun s u => compiled (s (r w)) (u 0) (s (r b)) (s (v 0))) pre₁ (out.rename r) ?_
  intro k Θ s u hZ2 move comp₁
  refine eliminate_objects hZ2 1 (fun t q => compiled (t (s (r w))) (q 0) (t (s (r b))) (t (s (v 1))))
    (of_eq (preimage_rename _ _ _ s) (move pre₂)) ((out.rename r).rename s) ?_
  intro j Ξ t q hZ3 up comp₂
  let e := t ∘ s ∘ r
  let map := t ∘ s
  let pair := SyntaxAtomSyntax.two (t (u 0)) (q 0)
  have carry {p : Formula m} (hp : Derives Γ p) : Derives Ξ (p.rename e) := by
    exact of_eq (by simp only [rename_comp]; rfl) (up (move (lift hp)))
  have hw3 := of_eq (omega_rename w e) (carry hw)
  have comp₁' := of_eq (compiled_rename _ _ _ _ t) (up comp₁)
  have mem₁ := Derives.conjL (ProjectCompilerCodeProperties.guards _ _ _ _ comp₁')
  have mem₂ := Derives.conjL (ProjectCompilerCodeProperties.guards _ _ _ _ comp₂)
  refine eliminate_objects hZ3 1 (fun a y => (Formula.mem (y 0) (a (e w))).conj
    (SyntaxLogicalSyntax.binaryCode kind (a (e w)) (a (t (u 0))) (a (q 0)) (y 0)))
    (SyntaxConstructors.exists_constructor hZ3 2 (SyntaxLogicalSyntax.binaryTag kind)
      (e w) pair hw3 (.conjI mem₁ (.conjI mem₂ (.eqRefl (e w))))) (((out.rename r).rename s).rename t) ?_
  intro g Λ a y hZ4 shift parent
  let d := a ∘ e
  let p := y 0
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Λ (P.rename d) :=
    of_eq (rename_comp P e a) (shift (carry hP))
  have hw4 := of_eq (omega_rename w d) (pass hw)
  have member₁ := SyntaxConstructors.child_member hZ4 2 (SyntaxLogicalSyntax.binaryTag kind) (d w)
    (SyntaxAtomSyntax.two (a (t (u 0))) (a (q 0))) p 0 hw4 (.conjR parent)
  have member₂ := SyntaxConstructors.child_member hZ4 2 (SyntaxLogicalSyntax.binaryTag kind) (d w)
    (SyntaxAtomSyntax.two (a (t (u 0))) (a (q 0))) p 1 hw4 (.conjR parent)
  have left := query (d w) p (a (t (u 0))) (d b) (a (map (v 0))) member₁
    (of_eq (compiled_rename _ _ _ _ a) (shift comp₁'))
  have right := query (d w) p (a (q 0)) (d b) (a (map (v 1))) member₂
    (of_eq (compiled_rename _ _ _ _ a) (shift comp₂))
  have native := of_eq (SyntaxLogicalSyntax.binaryCode_rename kind (r w) (v 0) (v 1) (r n) (a ∘ map))
    (of_eq (by simp only [rename_comp]; rfl) (shift (up (move (.conjL data)))))
  have encoded := ProjectCompilerCaseIntro.binary_case kind codeMatrix (parameters (d w))
    (d w) (d b) p (d n) _ _ _ _ (.conjI (.conjR parent) (.conjI left (.conjI right native)))
  have hp := ProjectCompilerCompleteIntro.of_cases hZ4 (d w) p (d b) (d n) (d z)
    hw4 (.conjL parent) (pass (.conjL (.conjL row))) (pass hn) (of_eq (empty_rename _ d) (pass hz))
    (ProjectCompilerCompleteConstructors.binary_cases kind _ _ _ _ _ encoded)
  exact of_eq (by simp only [out, preimage_rename, d, e, Function.comp_apply]) (intro_preimage _ _ _ _ hp)

private theorem from_members {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ih : Derives Γ (below w z n)) :
    Derives Γ (correct w z n) := by
  unfold correct
  apply Derives.allI
  apply Derives.impI
  let b := Fin.last m
  let T := formulaCode w.castSucc n.castSucc b z.castSucc
  let Δ := Context.add T (Context.image Formula.raise Γ)
  have t : Derives Δ T := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ T
  have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw T)
  have hz1 := of_eq (empty_rename z Fin.castSucc) (under hz T)
  have ih1 := of_eq (below_rename w z n Fin.castSucc) (under ih T)
  have cases := Derives.impE (.conjL (FormulaCodeRecursive.recursive_iff hZ1 w.castSucc n.castSucc b z.castSucc hw1)) t
  let row := FormulaCodeRecursiveSyntax.allCases w.castSucc n.castSucc b z.castSucc
  have natural := Derives.conjL cases
  have branches : Derives Δ row := .conjR cases
  apply Derives.disjE branches
  · exact atomic_preimage (ZFContext.add hZ1 _) _ _ _ _ (add hw1 _) (add hz1 _) (add natural _) (.hyp (Or.inl rfl))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact single_preimage (ZFContext.add (ZFContext.add hZ1 _) _) 4 false (Or.inl ⟨rfl,rfl⟩)
        _ _ _ _ (add (add hw1 _) _) (add (add hz1 _) _) (add (add natural _) _) (add (add ih1 _) _) (.hyp (Or.inl rfl))
    · apply Derives.disjE (.hyp (Or.inl rfl))
      · exact binary_preimage (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) 0
          _ _ _ _ (add (add (add hw1 _) _) _) (add (add (add hz1 _) _) _)
          (add (add (add natural _) _) _) (add (add (add ih1 _) _) _) (.hyp (Or.inl rfl))
      · apply Derives.disjE (.hyp (Or.inl rfl))
        · exact binary_preimage (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) _) 1
            _ _ _ _ (add (add (add (add hw1 _) _) _) _) (add (add (add (add hz1 _) _) _) _)
            (add (add (add (add natural _) _) _) _) (add (add (add (add ih1 _) _) _) _) (.hyp (Or.inl rfl))
        · apply Derives.disjE (.hyp (Or.inl rfl))
          · exact binary_preimage (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) _) _) 2
              _ _ _ _ (add (add (add (add (add hw1 _) _) _) _) _) (add (add (add (add (add hz1 _) _) _) _) _)
              (add (add (add (add (add natural _) _) _) _) _) (add (add (add (add (add ih1 _) _) _) _) _) (.hyp (Or.inl rfl))
          · apply Derives.disjE (.hyp (Or.inl rfl))
            · exact binary_preimage (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) _) _) _) 3
                _ _ _ _ (add (add (add (add (add (add hw1 _) _) _) _) _) _) (add (add (add (add (add (add hz1 _) _) _) _) _) _)
                (add (add (add (add (add (add natural _) _) _) _) _) _) (add (add (add (add (add (add ih1 _) _) _) _) _) _) (.hyp (Or.inl rfl))
            · apply Derives.disjE (.hyp (Or.inl rfl))
              · exact single_preimage (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) _) _) _) _) 9 true (Or.inr (Or.inl ⟨rfl,rfl⟩))
                  _ _ _ _ (add (add (add (add (add (add (add hw1 _) _) _) _) _) _) _) (add (add (add (add (add (add (add hz1 _) _) _) _) _) _) _)
                  (add (add (add (add (add (add (add natural _) _) _) _) _) _) _) (add (add (add (add (add (add (add ih1 _) _) _) _) _) _) _) (.hyp (Or.inl rfl))
              · exact single_preimage (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ1 _) _) _) _) _) _) _) 10 true (Or.inr (Or.inr ⟨rfl,rfl⟩))
                  _ _ _ _ (add (add (add (add (add (add (add hw1 _) _) _) _) _) _) _) (add (add (add (add (add (add (add hz1 _) _) _) _) _) _) _)
                  (add (add (add (add (add (add (add natural _) _) _) _) _) _) _) (add (add (add (add (add (add (add ih1 _) _) _) _) _) _) _) (.hyp (Or.inl rfl))

private def inductionMatrix : Formula 3 :=
  correct (0 : Fin 2).castSucc (1 : Fin 2).castSucc (Fin.last 2)

private theorem matrix_at {m} (v : Fin 2 → Fin m) (x : Fin m) :
    MinimalPredicates.pred inductionMatrix v x = correct (v 0) (v 1) x := by
  simp only [inductionMatrix, MinimalPredicates.pred, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Under arbitrary internal omega and bound scope, the original Project
compiler can produce the exact given pure formula code. -/
theorem exact_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (formulaCode w n b z)) : Derives Γ (preimage w b n) := by
  let params := SyntaxAtomSyntax.two w z
  have step : Derives Γ (SetInductionSyntax.progressive inductionMatrix params) := by
    simp only [SetInductionSyntax.progressive, SetInductionSyntax.below, matrix_at,
      ReplacementPredicates.paramsUp, params, SyntaxAtomSyntax.two, Fin.cases_zero]
    apply Derives.allI
    apply Derives.impI
    let I := below w.castSucc z.castSucc (Fin.last m)
    exact from_members (ZFContext.under hZ I) _ _ _
      (of_eq (omega_rename _ _) (under hw I)) (of_eq (empty_rename _ _) (under hz I)) (.hyp (Or.inl rfl))
  have all := SetInduction.all_holds inductionMatrix params
    (ZFContext.separation hZ inductionMatrix.neg) (ZFContext.arithmetic hZ).base.foundation
    (ZFContext.closed hZ ObjectTransitiveCover.source_cover) step
  have all' : Derives Γ (.all (correct w.castSucc z.castSucc (Fin.last m))) :=
    of_eq (by simp only [SetInductionSyntax.holds, matrix_at, ReplacementPredicates.paramsUp,
      params, SyntaxAtomSyntax.two, Fin.cases_zero]; rfl) all
  have now : Derives Γ (correct w z n) :=
    of_eq (by simp only [Formula.instantiate, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (Derives.allE n all')
  exact at_scope w z b n now ht

/-- Retain the exact body readback and the actual closed schema result. -/
def schemaProofData {m} (collection : Bool) (w z count n p q : Fin m)
    (scopes : Fin 4 → Fin m) : Formula m :=
  (compiled w p (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes) n).conj
    ((SchemaAxiomCompilation.schemaResult collection w count z p q scopes).conj
      (InternalAxiomProof.provable false w q))

private theorem schemaProofData_rename {m l} (collection : Bool) (w z count n p q : Fin m)
    (scopes : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (schemaProofData collection w z count n p q scopes).rename r =
      schemaProofData collection (r w) (r z) (r count) (r n) (r p) (r q) (r ∘ scopes) := by
  simp only [schemaProofData, Formula.rename, compiled_rename, Function.comp_def, SchemaIndexSyntax.sourceScope_map,
    SchemaAxiomCompilation.schemaResult_rename, InternalAxiomProof.provable_rename]

def schemaProof {m} (collection : Bool) (w z count n : Fin m) (scopes : Fin 4 → Fin m) : Formula m :=
  existsMany 2 (schemaProofData collection (old 2 w) (old 2 z) (old 2 count) (old 2 n)
    (slot 2 0) (slot 2 1) (old 2 ∘ scopes))

theorem schemaProof_rename {m l} (collection : Bool) (w z count n : Fin m)
    (scopes : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (schemaProof collection w z count n scopes).rename r =
      schemaProof collection (r w) (r z) (r count) (r n) (r ∘ scopes) := by
  simp only [schemaProof, existsMany_rename, schemaProofData_rename, lift_old, lift_slot, Function.comp_def]

/-- A pure bound-only matrix in any internal scope yields a checked
Separation or Collection axiom using that exact body. -/
theorem checked_schema {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (collection : Bool)
    (w z count n : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (typed : Derives Γ (formulaCode w n (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes) z)) :
    Derives Γ (schemaProof collection w z count n scopes) := by
  let b := SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes
  let out := schemaProof collection w z count n scopes
  refine eliminate_objects hZ 1 (fun r v => compiled (r w) (v 0) (r b) (r n))
    (exact_preimage hZ w z b n hw hz typed) out ?_
  intro l Δ r p hZ1 lift hc
  let sc := r ∘ scopes
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have zNat := SyntaxNumerals.range hZ1 0 (r w) (r z) hw1 hz1
  have raw := ProjectCompilerSourceValid.valid_input hZ1 (r w) (p 0) (r b) (r n) (r z) hw1 zNat hc
  have raw' : Derives Δ (ProjectSourceCodeSyntax.sourceCode (r w) (p 0)
      (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) sc) (r z)) :=
    of_eq (by simp only [b, sc, Function.comp_def, SchemaIndexSyntax.sourceScope_map]) raw
  have chain1 := of_eq (SchemaIndexSyntax.chain_rename count scopes r) (lift chain)
  have result := SchemaAxiomCompilation.schema_output_exists hZ1 collection (r w) (r count)
    (r z) (p 0) sc hw1 (lift hn) hz1 chain1 raw'
  refine eliminate_objects hZ1 1 (fun s v =>
    (Formula.mem (v 0) (s (r w))).conj
      (SchemaAxiomCompilation.schemaResult collection (s (r w)) (s (r count)) (s (r z)) (s (p 0)) (v 0) (s ∘ sc)))
    result (out.rename r) ?_
  intro k Θ s q hZ2 move hq
  let e := s ∘ r
  let scopes2 := s ∘ sc
  have hw2 := of_eq (omega_rename _ s) (move hw1)
  have hz2 := of_eq (empty_rename _ s) (move hz1)
  have raw2 : Derives Θ (ProjectSourceCodeSyntax.sourceCode (e w) (s (p 0))
      (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes2) (e z)) :=
    of_eq (by simp only [ProjectSourceCodeSyntax.sourceCode_rename, scopes2, e, Function.comp_def,
      SchemaIndexSyntax.sourceScope_map]) (move raw')
  have code := of_eq (compiled_rename (r w) (p 0) (r b) (r n) s) (move hc)
  have proof := InternalAxiomProof.from_schema_result hZ2 collection (e w) (q 0) (e count) (e z)
    (s (p 0)) scopes2 hw2 (move (lift hn)) hz2
    (of_eq (SchemaIndexSyntax.chain_rename (r count) sc s) (move chain1))
    (.conjL (ProjectCompilerCodeProperties.guards _ _ _ _ code)) (.conjL hq) raw2 (.conjR hq)
  have pair : Derives Θ (schemaProofData collection (e w) (e z) (e count) (e n)
      (s (p 0)) (q 0) scopes2) := by
    refine .conjI ?_ (.conjI (.conjR hq) proof)
    exact of_eq (by simp only [scopes2, sc, b, e, Function.comp_def, SchemaIndexSyntax.sourceScope_map]) code
  simp only [out, schemaProof_rename]
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two (s (p 0)) (q 0))
  exact of_eq (by simp only [schemaProofData_rename, Function.comp_def, assign_old, assign_slot] <;> rfl) pair

def checkedSchemaSentence {m} (collection : Bool) (w z count n : Fin m) (scopes : Fin 4 → Fin m) : Sentence :=
  (((omega w).conj ((empty z).conj ((Formula.mem count w).conj
    ((SchemaIndexSyntax.chain count scopes).conj
      (formulaCode w n (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes) z))))).imp
      (schemaProof collection w z count n scopes)).close

theorem checked_schema_kernel_certificate {m} (collection : Bool) (w z count n : Fin m) (scopes : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (checkedSchemaSentence collection w z count n scopes)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := (omega w).conj ((empty z).conj ((Formula.mem count w).conj
    ((SchemaIndexSyntax.chain count scopes).conj
      (formulaCode w n (SchemaIndexSyntax.sourceScope (SchemaAxiomCompilation.firstSite collection) scopes) z))))
  have input : Derives (Context.add E (SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  exact checked_schema (ZFContext.add (ZFContext.source_ZF m) E) collection w z count n scopes
    (.conjL input) (.conjL (.conjR input)) (.conjL (.conjR (.conjR input)))
    (.conjL (.conjR (.conjR (.conjR input)))) (.conjR (.conjR (.conjR (.conjR input))))

end PPAC.Migration.SchemaBodyReification
