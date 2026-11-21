import PPAC.Migration.ForcingUniversalTransfer
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingCollectionAntecedent
import PPAC.Migration.ForcingCollectionPrefix
import PPAC.Migration.Internal.LogicalRule18Head
import PPAC.Migration.Internal.LogicalRule19Head
import PPAC.Migration.Internal.AtomicProgramAlignment

namespace PPAC.Migration.ForcingCollectionPoint
open Internal Source SourceLogic SourceAlgebra OmegaSyntax HornExprSyntax
open YesMetaZFC.Automation
open ObjectTreeTemplate (Template)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open SyntaxRenameQuerySyntax (of_eq)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test := OriginalAxiomCodeTest.test false
private def iffDirection (back : Bool) : Template 3 :=
  .binary 7 (.binary 8 (.hole 1) (.hole 2))
    (if back then .binary 7 (.hole 2) (.hole 1) else .binary 7 (.hole 1) (.hole 2))

/-- Original rules 18 and 19 extract the forward and reverse implications
from the same internally coded biconditional. -/
private theorem biconditional_direction {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (back : Bool)
    (w z b A B E I : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (formulaCode w A z b)) (hb : Derives Γ (formulaCode w B z b))
    (eqn : Derives Γ (binaryCode 3 w A B E))
    (arr : Derives Γ (binaryCode 2 w (if back then B else A) (if back then A else B) I)) :
    Derives Γ (implication test w z b E I) := by
  let env := SetLanguage.args3 b A B
  have ag := FormulaCodeProperties.guards _ _ _ _ ha
  have bg := FormulaCodeProperties.guards _ _ _ _ hb
  have hn : Derives Γ (environmentNat 3 w env) :=
    .conjI (.conjR (.conjR ag)) (.conjI (.conjL ag) (.conjI (.conjL bg) HornRuleSyntax.truth_proved))
  let out := implication test w z b E I
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (graph (iffDirection back).expr (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf (iffDirection back).expr w env hw hn) out ?_
  intro l Δ r v zf₁ lift ax
  let env' := r ∘ env
  have hn' := of_eq (environmentNat_rename _ _ _ r) (lift hn)
  have hω := of_eq (omega_rename _ r) (lift hw)
  have h0 := of_eq (empty_rename _ r) (lift hz)
  have types : Derives Δ (LogicalStaticQueries.types 2 false (r w) (r z) env') :=
    .conjI (of_eq (formulaCode_rename _ _ _ _ r) (lift ha))
      (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (lift hb)) HornRuleSyntax.truth_proved)
  have vars (i : Fin 3) (hit : i ∈ (iffDirection back).expr.variables) :
      Derives Δ (formulaCode (r w) (env' i) (r z) (r b)) := by
    have ids : i = 1 ∨ i = 2 := by
      cases back <;> simpa [iffDirection, Template.expr, ObjectHorn.Expr.node, ObjectHorn.Expr.list,
        ObjectHorn.Expr.variables, or_assoc, or_left_comm, or_comm] using hit
    obtain rfl | rfl := ids
    · exact of_eq (formulaCode_rename _ _ _ _ r) (lift ha)
    · exact of_eq (formulaCode_rename _ _ _ _ r) (lift hb)
  have proof := InternalProofTemplates.template_axiom zf₁ test (if back then 19 else 18) (iffDirection back)
    (by cases back <;> simp [iffDirection, InternalProofTemplates.admissible])
    (by cases back
        · change ObjectLogicalAxiom.rule18 ∈ ObjectLogicalAxiom.shapes
          simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]
        · change ObjectLogicalAxiom.rule19 ∈ ObjectLogicalAxiom.shapes
          simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or])
    (r w) (r z) (v 0) env' hω h0 (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ r) (lift (.conjR ag)))
    hn' types vars (.conjR ax)
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  apply ForcingDensityGuards.implication_intro _ _ _ _ _ _ _ proof
  have eqn' := of_eq (binaryCode_rename _ _ _ _ _ r) (lift eqn)
  have arr' := of_eq (binaryCode_rename _ _ _ _ _ r) (lift arr)
  cases back
  · have pair : LogicalRule18Head.fields1 env' = SyntaxAtomSyntax.two (r A) (r B) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    have pair₂ : LogicalRule18Head.fields2 env' = SyntaxAtomSyntax.two (r A) (r B) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    have left := Derives.impE (.conjR (LogicalRule18Head.node1_iff zf₁ _ _ env' hω hn'))
      (of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 8 (r w) f (r E)) pair).symm eqn')
    have right := Derives.impE (.conjR (LogicalRule18Head.node2_iff zf₁ _ _ env' hω hn'))
      (of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 7 (r w) f (r I)) pair₂).symm arr')
    have fields : LogicalRule18Head.fields3 env' (r E) (r I) = SyntaxAtomSyntax.two (r E) (r I) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    exact of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 7 (r w) f (v 0)) fields)
      (.impE (.conjL (LogicalRule18Head.node3_iff zf₁ _ _ _ _ env' hω hn' left right)) (.conjR ax))
  · have pair : LogicalRule19Head.fields1 env' = SyntaxAtomSyntax.two (r A) (r B) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    have pair₂ : LogicalRule19Head.fields2 env' = SyntaxAtomSyntax.two (r B) (r A) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    have left := Derives.impE (.conjR (LogicalRule19Head.node1_iff zf₁ _ _ env' hω hn'))
      (of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 8 (r w) f (r E)) pair).symm eqn')
    have right := Derives.impE (.conjR (LogicalRule19Head.node2_iff zf₁ _ _ env' hω hn'))
      (of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 7 (r w) f (r I)) pair₂).symm arr')
    have fields : LogicalRule19Head.fields3 env' (r E) (r I) = SyntaxAtomSyntax.two (r E) (r I) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun e => Fin.elim0 e) j) i
    exact of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 2 7 (r w) f (v 0)) fields)
      (.impE (.conjL (LogicalRule19Head.node3_iff zf₁ _ _ _ _ env' hω hn' left right)) (.conjR ax))

/-- At a fixed fresh index, (A ↔ J ∧ W) gives the actual Collection instance A → W. -/
theorem project_witness {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b G A J W both E target : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (ha : Derives Γ (formulaCode w A z b))
    (hj : Derives Γ (formulaCode w J z b)) (hwit : Derives Γ (formulaCode w W z b))
    (hBoth : Derives Γ (formulaCode w both z b)) (hE : Derives Γ (formulaCode w E z b))
    (eqn : Derives Γ (binaryCode 3 w A both E)) (pair : Derives Γ (binaryCode 0 w J W both))
    (arr : Derives Γ (binaryCode 2 w A W target))
    (positive : Derives Γ (implication test w z b G E)) : Derives Γ (implication test w z b G target) := by
  let out := implication test w z b G target
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 (r w) (SyntaxAtomSyntax.two (r A) (r both)) (v 0) (r z) (r b)))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingDensityGuards.implication_exists zf w z b A both hw ha hBoth)) out ?_
  intro l Δ r v zf₁ lift impl
  have hω := of_eq (omega_rename _ r) (lift hw)
  have h0 := of_eq (empty_rename _ r) (lift hz)
  have typ {K : Fin m} (p : Derives Γ (formulaCode w K z b)) := of_eq (formulaCode_rename _ _ _ _ r) (lift p)
  have iTyped := Derives.conjR (.conjR impl)
  have iCode := Derives.conjL (.conjR impl)
  have pI := ForcingRelationGuardProof.chain zf₁ test (r w) (r z) (r b) (r G) (r E) (v 0) hω h0 (typ hG) (typ hE)
    iTyped (of_eq (implication_rename _ _ _ _ _ _ r) (lift positive))
    (biconditional_direction zf₁ false _ _ _ _ _ _ _ hω h0 (typ ha) (typ hBoth)
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift eqn)) iCode)
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine ForcingUniversalTransfer.implication_at_query zf₁ _ _ _ _ _ _ _ _ _ _ hω h0
    (typ hG) (typ ha) (typ ha) (typ hBoth) (typ hwit) iTyped iCode
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift arr)) pI ?_
  intro k Ξ s H zf₂ move _ hH hA applyLeft
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (move (lift p))
  have typeAt {K : Fin m} (p : Derives Γ (formulaCode w K z b)) := of_eq (formulaCode_rename _ _ _ _ e) (pass p)
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  exact ForcingRelationGuardProof.chain zf₂ test _ _ _ _ _ _ omega' zero hH (typeAt hBoth) (typeAt hwit)
    (applyLeft hA) (ForcingRelationGuardProof.project zf₂ test true _ _ _ _ _ _ omega' zero (typeAt hj)
      (typeAt hwit) (typeAt hBoth) (of_eq (binaryCode_rename _ _ _ _ _ e) (pass pair)))

def leftOf (expr : ObjectHorn.Expr 3) : ObjectHorn.Expr 3 :=
  match expr with
  | .node _ [a, _] => a
  | e => e

def rightOf (expr : ObjectHorn.Expr 3) : ObjectHorn.Expr 3 :=
  match expr with
  | .node _ [_, b] => b
  | e => e

structure Reading {m : Nat} (Γ : Context m) (kind : Fin 4) (expr : ObjectHorn.Expr 3)
    (env : Fin 3 → Fin m) (w z b a T S parent result : Fin m) where
  leftRaw : Fin m
  rightRaw : Fin m
  left : Fin m
  right : Fin m
  leftExpr : Derives Γ (graph (leftOf expr) w env leftRaw)
  rightExpr : Derives Γ (graph (rightOf expr) w env rightRaw)
  head : Derives Γ (binaryCode kind w leftRaw rightRaw parent)
  queries : Derives Γ (ForcingFormulaDiagram.binaryData kind w T S a z z b leftRaw rightRaw result left right)

def Reading.map {m l : Nat} {Γ : Context m} {Δ : Context l} {kind : Fin 4}
    {expr : ObjectHorn.Expr 3} {env : Fin 3 → Fin m} {w z b a T S parent result : Fin m}
    (v : Reading Γ kind expr env w z b a T S parent result)
    (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Reading Δ kind expr (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) (r parent) (r result) :=
  ⟨r v.leftRaw, r v.rightRaw, r v.left, r v.right, of_eq (graph_rename _ _ _ _ r) (move v.leftExpr),
    of_eq (graph_rename _ _ _ _ r) (move v.rightExpr), of_eq (binaryCode_rename _ _ _ _ _ r) (move v.head),
    of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move v.queries)⟩

theorem with_reading {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (kind : Fin 4) (expr : ObjectHorn.Expr 3) (env : Fin 3 → Fin m) (w z b a T S parent result : Fin m)
    (shape : expr = .node (.literal (SyntaxLogicalSyntax.binaryTag kind)) [leftOf expr, rightOf expr])
    (hw : Derives Γ (omega w)) (inputs : Derives Γ (environmentNat 3 w env))
    (root : Derives Γ (graph expr w env parent))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b parent result)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Reading Δ kind expr (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) (r parent) (r result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj (graph (leftOf expr) (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf (leftOf expr) w env hw inputs) out ?_
  intro l Δ r x zf₁ lift hx
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj (graph (rightOf expr) (s (r w))
    (s ∘ r ∘ env) (v 0))) (HornExprExistence.exists_value zf₁ (rightOf expr) (r w) (r ∘ env)
      (of_eq (omega_rename _ r) (lift hw)) (of_eq (environmentNat_rename _ _ _ r) (lift inputs))) (out.rename r) ?_
  intro k Ξ s y zf₂ move hy
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (lift h))
  let xs : Fin 2 → Fin k := SyntaxAtomSyntax.two (s (x 0)) (y 0)
  let es : Fin 2 → ObjectHorn.Expr 3 := Fin.cases (leftOf expr) (fun _ => rightOf expr)
  have left := of_eq (graph_rename _ _ _ _ s) (move (.conjR hx))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have atRoot := of_eq (graph_rename _ _ _ _ e) (pass root)
  have actualShape : expr = .node (.literal (SyntaxLogicalSyntax.binaryTag kind)) (List.ofFn es) := shape
  have args (i : Fin 2) : Derives Ξ (graph (es i) (e w) (e ∘ env) (xs i)) := by
    exact Fin.cases left (fun j => Fin.cases (.conjR hy) (fun h => Fin.elim0 h) j) i
  have ctor : Derives Ξ (binaryCode kind (e w) (s (x 0)) (y 0) (e parent)) := by
    exact .impE (.conjL (HornExprConstructor.constructor_iff zf₂ 2 _ es (e w) (e parent) (e ∘ env) xs
      hω (of_eq (environmentNat_rename _ _ _ e) (pass inputs)) args))
      (of_eq (congrArg (fun p => graph p (e w) (e ∘ env) (e parent)) actualShape) atRoot)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 2 (fun t v => ForcingFormulaDiagram.binaryData kind (t (e w)) (t (e T)) (t (e S))
    (t (e a)) (t (e z)) (t (e z)) (t (e b)) (t (s (x 0))) (t (y 0)) (t (e result)) (v 0) (v 1))
    (ForcingFormulaDiagram.binary_output zf₂ kind _ _ _ _ _ _ _ _ _ _ _ hω ctor
      (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query))) (out.rename e) ?_
  intro j Ω t v zf₃ up data
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) zf₃ (fun h => of_eq (rename_comp _ e t) (up (pass h)))
    ⟨t (s (x 0)), t (y 0), v 0, v 1, of_eq (graph_rename _ _ _ _ t) (up left),
      of_eq (graph_rename _ _ _ _ t) (up (.conjR hy)), of_eq (binaryCode_rename _ _ _ _ _ t) (up ctor), data⟩)

open ForcingFilterAssignment (pointEquation)

/-- Use the reverse direction of the actual V-equation. The two supplied
proofs refer to the queried product membership and existential projection. -/
theorem valid_of_product_and_seed {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {env : Fin 3 → Fin m} {w z b a T S raw Q G : Fin m}
    (v : Reading Γ 3 pointEquation env w z b a T S raw Q)
    (p : Reading Γ 0 (rightOf pointEquation) env w z b a T S v.rightRaw v.right)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (eqType : Derives Γ (formulaCode w Q z b)) (eqn : Derives Γ (implication test w z b G Q))
    (inProduct : Derives Γ (implication test w z b G p.left))
    (hasSeed : Derives Γ (implication test w z b G p.right)) : Derives Γ (implication test w z b G v.left) := by
  have htL := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR p.queries))
  have htR := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR p.queries))
  have targetType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR v.queries))
  have bothType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR v.queries))
  have both := ForcingProofContext.join zf test _ _ _ _ _ _ _ hw hz hG htL htR (.conjL p.queries) inProduct hasSeed
  let out := implication test w z b G v.left
  refine eliminate_objects zf 1 (fun r i => (Formula.mem (i 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 (r w) (SyntaxAtomSyntax.two (r v.right) (r v.left)) (i 0) (r z) (r b)))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingDensityGuards.implication_exists zf w z b v.right v.left hw bothType targetType)) out ?_
  intro l Δ r i zf₁ move impl
  have hω := of_eq (omega_rename _ r) (move hw)
  have h0 := of_eq (empty_rename _ r) (move hz)
  have typed {c} (t : Derives Γ (formulaCode w c z b)) := of_eq (formulaCode_rename _ _ _ _ r) (move t)
  have reverse := biconditional_direction zf₁ true _ _ _ _ _ _ _ hω h0 (typed targetType) (typed bothType)
    (of_eq (binaryCode_rename _ _ _ _ _ r) (move (.conjL v.queries))) (.conjL (.conjR impl))
  have arr := ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ hω h0 (typed hG) (typed eqType)
    (.conjR (.conjR impl)) (of_eq (implication_rename _ _ _ _ _ _ r) (move eqn)) reverse
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm (ForcingDensityGuards.apply_under_background zf₁ _ _ _ _ _ _ _
    hω h0 (typed hG) (typed bothType) (typed targetType) (.conjL (.conjR impl))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move both)) arr)

/-- Read both directions of the ground Separation instance at the same
element, under any local guard which establishes the instantiated equation. -/
theorem filter_membership_iff {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {env : Fin 3 → Fin m} {w z b a T S raw Q G : Fin m}
    (v : Reading Γ 3 pointEquation env w z b a T S raw Q)
    (p : Reading Γ 0 (rightOf pointEquation) env w z b a T S v.rightRaw v.right)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (eqType : Derives Γ (formulaCode w Q z b)) (eqn : Derives Γ (implication test w z b G Q)) :
    Derives Γ (implication test w z b G v.left) ↔
      Derives Γ (implication test w z b G p.left) ∧ Derives Γ (implication test w z b G p.right) := by
  refine ⟨fun member => ?_, fun facts => valid_of_product_and_seed zf v p hw hz hG eqType eqn facts.1 facts.2⟩
  have nameType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR v.queries))
  have bothType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR v.queries))
  have productType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR p.queries))
  have predType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR p.queries))
  have both : Derives Γ (implication test w z b G v.right) := by
    let out := implication test w z b G v.right
    refine eliminate_objects zf 1 (fun r i => (Formula.mem (i 0) (r w)).conj
      (FormulaCodeConstructSyntax.typedAt 2 7 (r w) (SyntaxAtomSyntax.two (r v.left) (r v.right)) (i 0) (r z) (r b)))
      (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
        (ForcingDensityGuards.implication_exists zf w z b v.left v.right hw nameType bothType)) out ?_
    intro l Δ r i zf₁ move impl
    have hω := of_eq (omega_rename _ r) (move hw)
    have h0 := of_eq (empty_rename _ r) (move hz)
    have typ {x} (t : Derives Γ (formulaCode w x z b)) := of_eq (formulaCode_rename _ _ _ _ r) (move t)
    have arr := biconditional_direction zf₁ false _ _ _ _ _ _ _ hω h0 (typ nameType) (typ bothType)
      (of_eq (binaryCode_rename _ _ _ _ _ r) (move (.conjL v.queries))) (.conjL (.conjR impl))
    have under := ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ hω h0 (typ hG) (typ eqType)
      (.conjR (.conjR impl)) (of_eq (implication_rename _ _ _ _ _ _ r) (move eqn)) arr
    exact of_eq (implication_rename _ _ _ _ _ _ r).symm (ForcingDensityGuards.apply_under_background zf₁ _ _ _ _ _ _ _
      hω h0 (typ hG) (typ nameType) (typ bothType) (.conjL (.conjR impl))
      (of_eq (implication_rename _ _ _ _ _ _ r) (move member)) under)
  exact ⟨ForcingRelationGuardProof.chain zf test _ _ _ _ _ _ hw hz hG bothType productType both
      (ForcingRelationGuardProof.project zf test false _ _ _ _ _ _ hw hz productType predType bothType (.conjL p.queries)),
    ForcingRelationGuardProof.chain zf test _ _ _ _ _ _ hw hz hG bothType predType both
      (ForcingRelationGuardProof.project zf test true _ _ _ _ _ _ hw hz productType predType bothType (.conjL p.queries))⟩

/-- Match the Collection point to the two actual query results A and W.
The intervening product-membership operand is already accounted for. -/
private def MatchedTarget {m : Nat} (Γ : Context m) (env : Fin 3 → Fin m) (w z b a T S raw equation target : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    ∀ v : Reading Δ 3 pointEquation (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) (r raw) (r equation),
    ∀ p : Reading Δ 0 (rightOf pointEquation) (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) v.rightRaw v.right,
      Derives Δ (binaryCode 2 (r w) v.left p.right (r target))

private theorem project_equation {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (env : Fin 3 → Fin m) (w z b a T S raw equation target G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (inputs : Derives Γ (environmentNat 3 w env))
    (hg : Derives Γ (formulaCode w G z b)) (root : Derives Γ (graph pointEquation w env raw))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b raw equation))
    (positive : Derives Γ (implication test w z b G equation)) (matched : MatchedTarget Γ env w z b a T S raw equation target) :
    Derives Γ (implication test w z b G target) := by
  let out := implication test w z b G target
  refine with_reading zf 3 pointEquation env w z b a T S raw equation rfl hw inputs root query out ?_
  intro l Δ r zf₁ lift v
  refine with_reading zf₁ 0 (rightOf pointEquation) (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S)
    v.rightRaw v.right rfl (of_eq (omega_rename _ r) (lift hw)) (of_eq (environmentNat_rename _ _ _ r) (lift inputs))
    v.rightExpr (.conjR (.conjR v.queries)) (out.rename r) ?_
  intro k Ξ s zf₂ move p
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (lift h))
  let u := v.map s move
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact project_witness zf₂ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (formulaCode_rename _ _ _ _ e) (pass hg))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR u.queries)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR p.queries)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR p.queries)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR u.queries)))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query)))
    (.conjL u.queries) (.conjL p.queries) (matched e zf₂ pass u p)
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass positive))


private theorem member_at_fields {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bound : Bool)
    {f : Fin m} (w z one scope a T S raw q sym x y index parent : Fin m) (hw : Derives Γ (omega w))
    (h0 : Derives Γ (.mem z w)) (h1 : Derives Γ (.mem one w))
    (zeroVar : Derives Γ (SyntaxVariableSyntax.code true w z x))
    (oneVar : Derives Γ (SyntaxVariableSyntax.code bound w one y))
    (ctor : Derives Γ (SyntaxAtomSyntax.memberCode w sym x y raw))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a f z scope raw q))
    (iField : Derives Γ (StructuralListFieldSyntax.field w T z index))
    (vField : Derives Γ (StructuralListFieldSyntax.field w (SyntaxIndexMapSyntax.selectMap bound T S) one parent)) :
    Derives Γ (SyntaxAtomSyntax.memberCode w sym index parent q) := by
  let out := SyntaxAtomSyntax.memberCode w sym index parent q
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  refine eliminate_objects zf 2 (fun r u => ForcingFormulaAtoms.atomData true (r w) (r sym) (r T) (r S)
    (r a) (r f) (r z) (r scope) (r x) (r y) (r q) (u 0) (u 1))
    (ForcingFormulaAtoms.atom_output zf true w sym T S a f z scope raw x y q hw ctor query) out ?_
  intro l Δ r u zf₁ lift read
  have hω := of_eq (omega_rename _ r) (lift hw)
  have hs := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift lists)
  have lookup (which : Bool) {j var value dst : Fin l} (natural : Derives Δ (.mem j (r w)))
      (term : Derives Δ (SyntaxVariableSyntax.code which (r w) j var))
      (replay : Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r T) (r S) (r a) (r f) (r z) (r scope) var value))
      (field : Derives Δ (StructuralListFieldSyntax.field (r w) (SyntaxIndexMapSyntax.selectMap which (r T) (r S)) j dst)) : Derives Δ (.equal value dst) := by
    have found := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₁ which
      _ _ _ _ _ _ _ var value j hω hs term)) replay)
    exact StructuralListFieldValues.unique zf₁ _ _ _ _ _ hω natural found field
  have left := lookup true (lift h0) (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift zeroVar))
    (.conjL (.conjR read)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (lift iField))
  have selection : r (SyntaxIndexMapSyntax.selectMap bound T S) = SyntaxIndexMapSyntax.selectMap bound (r T) (r S) := by cases bound <;> rfl
  have right := lookup bound (lift h1) (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift oneVar))
    (.conjR (.conjR read)) (selection ▸ of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (lift vField))
  exact of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ r).symm
    (SyntaxRenameAtomicSubst.member_y _ _ _ _ _ _ right (SyntaxRenameAtomicSubst.member_x _ _ _ _ _ _ left (.conjL read)))

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree)

def memberTree (bound : Bool) (k : Nat) : Tree :=
  let leaf (i : Nat) := Tree.node i []
  Tree.node 2 [leaf 0, Tree.node 0 ([leaf 0]), Tree.node (SyntaxVariableSyntax.tag bound) ([leaf k])]

abbrev boundMemberTree := memberTree true

theorem quoted_member_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bound : Bool) (k : Nat)
    {w z pos scope a f T S raw q sym x Y : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral k pos)) (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (quoted : Derives Γ (OriginalTreeQuotationSyntax.tree (memberTree bound k) w raw))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a f z scope raw q))
    (xAt : Derives Γ (StructuralListFieldSyntax.field w T z x)) (yAt : Derives Γ (StructuralListFieldSyntax.field w (SyntaxIndexMapSyntax.selectMap bound T S) pos Y)) :
    Derives Γ (SyntaxAtomSyntax.memberCode w sym x Y q) := by
  let leaves : Fin 3 → Tree := Fin.cases (.node 0 []) (Fin.cases (.node 0 [.node 0 []]) (fun _ => .node (SyntaxVariableSyntax.tag bound) [.node k []]))
  refine ProjectCompilerQuotation.eliminate_quotations zf 3 leaves w hw _ ?_
  intro l Δ r v zf₁ move terms
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have nt := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move num)
  have code := OriginalQuotationNodeFields.tree_to_constructor zf₁ 0 [] (r w) (v 0) Fin.elim0 wt (.eqRefl _) (terms 0)
  have zeroVar := OriginalQuotationVariableFields.variable_of_tree zf₁ true 0 _ _ (v 1) wt zt (terms 1)
  have setVar := OriginalQuotationVariableFields.variable_of_tree zf₁ bound k _ _ (v 2) wt nt (terms 2)
  have head := OriginalQuotationNodeFields.tree_to_constructor zf₁ 2 [leaves 0, leaves 1, leaves 2] _ (r raw) v wt
    (.conjI (terms 0) (.conjI (terms 1) (.conjI (terms 2) (.eqRefl _))))
    (of_eq (OriginalTreeQuotationSyntax.tree_rename _ _ _ r) (move quoted))
  have ar : v = SyntaxAtomSyntax.three (v 0) (v 1) (v 2) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
  have selection : r (SyntaxIndexMapSyntax.selectMap bound T S) = SyntaxIndexMapSyntax.selectMap bound (r T) (r S) := by cases bound <;> rfl
  have found := member_at_fields zf₁ bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ wt (SyntaxNumerals.range zf₁ 0 _ _ wt zt)
    (SyntaxNumerals.range zf₁ k _ _ wt nt) zeroVar setVar
    (of_eq (congrArg (fun a => SyntaxNodeSyntax.constructor 3 2 (r w) a (r raw)) ar) head)
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move xAt))
    (selection ▸ of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move yAt))
  have same := SyntaxConstructors.unique zf₁ 0 0 _ Fin.elim0 _ _ wt code (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move symbol))
  exact of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ r).symm (AtomicProgramAlignment.member_symbol_subst _ _ _ _ _ _ same found)

abbrev quoted_bound_member_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) := quoted_member_at zf true

def boundMember (k : Nat) : ObjectHorn.Expr 3 :=
  .node (.literal 2) [(.leaf 0 : Template 3).expr, (.unary 0 (.leaf 0) : Template 3).expr,
    (.unary 0 (.leaf k) : Template 3).expr]

theorem with_member_head {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (k : Nat)
    (env : Fin 3 → Fin m) (w z numeral raw : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral k numeral)) (inputs : Derives Γ (environmentNat 3 w env))
    (origin : Derives Γ (graph (boundMember k) w env raw)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 3 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) (v 0)) →
      Derives Δ (SyntaxVariableSyntax.code true (r w) (r z) (v 1)) →
      Derives Δ (SyntaxVariableSyntax.code true (r w) (r numeral) (v 2)) →
      Derives Δ (SyntaxAtomSyntax.memberCode (r w) (v 0) (v 1) (v 2) (r raw)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let e0 : Template 3 := .leaf 0
  let x0 : Template 3 := .unary 0 (.leaf 0)
  let x1 : Template 3 := .unary 0 (.leaf k)
  let parts := SetLanguage.args3 e0 x0 x1
  let filler : Fin 3 → YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree := fun _ => .node 0 []
  refine ProjectCompilerQuotation.eliminate_quotations zf 3 (fun j => (parts j).plug filler) w hw out ?_
  intro l Δ r v zf₁ lift quoted
  have hω := of_eq (omega_rename _ r) (lift hw)
  let es := fun j => (parts j).expr
  have hg (j : Fin 3) : Derives Δ (graph (es j) (r w) (r ∘ env) (v j)) := by
    refine InternalProofTemplates.quotation_graph (parts j) filler zf₁ (r w) (v j) (r ∘ env) hω ?_ (quoted j)
    intro n hit
    have none (j : Fin 3) : (parts j).expr.variables = [] := by
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun i => Fin.cases rfl (fun e => Fin.elim0 e) i) j) j
    rw [none] at hit
    exact False.elim (List.not_mem_nil hit)
  have head : Derives Δ (SyntaxAtomSyntax.memberCode (r w) (v 0) (v 1) (v 2) (r raw)) := by
    have ctor := Derives.impE (.conjL (HornExprConstructor.constructor_iff zf₁ 3 2 es (r w) (r raw)
      (r ∘ env) v hω (of_eq (environmentNat_rename _ _ _ r) (lift inputs)) hg)) (of_eq (graph_rename _ _ _ _ r) (lift origin))
    have tuple : v = SyntaxAtomSyntax.three (v 0) (v 1) (v 2) := by
      funext k
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun i => Fin.cases rfl (fun e => Fin.elim0 e) i) j) k
    exact of_eq (congrArg (fun f => SyntaxNodeSyntax.constructor 3 2 (r w) f (r raw)) tuple) ctor
  have h0 := of_eq (empty_rename _ r) (lift hz)
  have oneN := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift num)
  have zeroVar := OriginalQuotationVariableFields.variable_of_tree zf₁ true 0 (r w) (r z) (v 1) hω h0 (quoted 1)
  have oneVar := OriginalQuotationVariableFields.variable_of_tree zf₁ true k (r w) (r numeral) (v 2) hω oneN (quoted 2)
  have symbol := OriginalQuotationNodeFields.tree_to_constructor zf₁ 0 [] (r w) (v 0) Fin.elim0 hω (.eqRefl _) (quoted 0)
  exact use r v zf₁ lift symbol zeroVar oneVar head

/-- Recover both terms of the substituted membership itself and the exact source
    slots that produced them. This also applies after the table has been weakened. -/
theorem with_bound_members {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (k : Nat)
    {env : Fin 3 → Fin m} {w z numeral b a T S raw q sym : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (num : Derives Γ (SyntaxNumeralSyntax.numeral k numeral))
    (inputs : Derives Γ (environmentNat 3 w env)) (origin : Derives Γ (graph (boundMember k) w env raw))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b raw q))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i set : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r sym) i set (r q)) →
      Derives Δ ((Formula.mem (r z) (r a)).conj (StructuralListFieldSyntax.field (r w) (r T) (r z) i)) →
      Derives Δ ((Formula.mem (r numeral) (r a)).conj (StructuralListFieldSyntax.field (r w) (r T) (r numeral) set)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_member_head zf k env w z numeral raw hw hz num inputs origin out ?_
  intro l Δ r vars zf₁ move code zeroVar setVar head
  have wt := of_eq (omega_rename _ r) (move hw)
  have same := SyntaxConstructors.unique zf₁ 0 0 _ Fin.elim0 _ _ wt code
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move symbol))
  have atQ := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  refine eliminate_objects zf₁ 2 (fun s v => ForcingFormulaAtoms.atomData true (s (r w)) (s (vars 0))
    (s (r T)) (s (r S)) (s (r a)) (s (r z)) (s (r z)) (s (r b)) (s (vars 1)) (s (vars 2)) (s (r q)) (v 0) (v 1))
    (ForcingFormulaAtoms.atom_output zf₁ true _ _ _ _ _ _ _ _ _ _ _ _ wt head atQ) (out.rename r) ?_
  intro n Θ s v zf₂ step fields
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (step (move p))
  have om := of_eq (omega_rename _ e) (pass hw)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)))
  have atSlot {j x y : Fin n} (variableCode : Derives Θ (SyntaxVariableSyntax.code true (e w) j x))
      (sub : Derives Θ (SyntaxCodedMixedTermSyntax.substituted (e w) (e T) (e S) (e a) (e z) (e z) (e b) x y)) :=
    Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₂ true _ _ _ _ _ _ _ x y j om lists variableCode)) sub
  have field₀ := atSlot (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step zeroVar)) (.conjL (.conjR fields))
  have fieldSet := atSlot (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step setVar)) (.conjR (.conjR fields))
  have code' := AtomicProgramAlignment.member_symbol_subst _ _ _ _ _ _ (step same) (.conjL fields)
  exact of_eq (rename_comp out r s).symm (use e (v 0) (v 1) zf₂ pass code' field₀ fieldSet)

/-- Read membership in the original V or Y table, including the shifted
parent slot. Both queried terms and the relation symbol are checked. -/
theorem bound_member_at {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (k : Nat)
    (env : Fin 3 → Fin m) (w z numeral b a T S raw q sym index parent : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (num : Derives Γ (SyntaxNumeralSyntax.numeral k numeral))
    (inputs : Derives Γ (environmentNat 3 w env)) (origin : Derives Γ (graph (boundMember k) w env raw))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b raw q))
    (zero : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (indexAt : Derives Γ (StructuralListFieldSyntax.field w T z index))
    (parentAt : Derives Γ (StructuralListFieldSyntax.field w T numeral parent)) :
    Derives Γ (SyntaxAtomSyntax.memberCode w sym index parent q) := by
  refine with_member_head zf k env w z numeral raw hw hz num inputs origin _ ?_
  intro l Δ r v zf₁ move symbol zeroVar parentVar head
  have hω := of_eq (omega_rename _ r) (move hw)
  have same := SyntaxConstructors.unique zf₁ 0 0 (r w) Fin.elim0 (v 0) (r sym) hω symbol
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move zero))
  have actual := member_at_fields zf₁ true _ _ _ _ _ _ _ _ _ _ _ _ _ _ hω
    (move (SyntaxNumerals.range zf 0 _ _ hw hz)) (move (SyntaxNumerals.range zf k _ _ hw num))
    zeroVar parentVar head (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move indexAt))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move parentAt))
  exact of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ r).symm
    (AtomicProgramAlignment.member_symbol_subst _ _ _ _ _ _ same actual)

/-- Compare the actual membership outputs at bound indices zero and one in
two different source scopes, using the shared fresh index and domain term. -/
private theorem same_membership {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (env : Fin 3 → Fin m) (w z one scope i a T S ca CT CS raw left right : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (succ_ : Derives Γ (successor one z))
    (inputs : Derives Γ (environmentNat 3 w env)) (origin : Derives Γ (graph (leftOf pointEquation) w env raw))
    (sep : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z scope raw left))
    (coll : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w CT CS ca z z scope raw right))
    (shared : Derives Γ (ForcingCollectionPrefix.common w z one i T CT)) : Derives Γ (.equal right left) := by
  let out := Formula.equal right left
  have oneAt := SyntaxNumeralSyntax.intro_succ 0 one z hz succ_
  refine with_member_head zf 1 env w z one raw hw hz oneAt inputs origin out ?_
  intro l Δ r v zf₁ lift _ zeroVar oneVar head
  have hω := of_eq (omega_rename _ r) (lift hw)
  have h0 := of_eq (empty_rename _ r) (lift hz)
  have oneN := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift oneAt)
  refine eliminate_objects zf₁ 1 (fun s p => ForcingCollectionPrefix.entries (s (r w)) (s (r z)) (s (r one))
    (s (r i)) (p 0) (s (r T)) (s (r CT)))
    (of_eq (ForcingCollectionPrefix.common_rename _ _ _ _ _ _ r) (lift shared)) (out.rename r) ?_
  intro k Ξ s p zf₂ up entries
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (lift h))
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have zN := up (SyntaxNumerals.range zf₁ 0 _ _ hω h0)
  have oN := up (SyntaxNumerals.range zf₁ 1 _ _ hω oneN)
  have var₀ := of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (up zeroVar)
  have var₁ := of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (up oneVar)
  have root := of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ s) (up head)
  have c := member_at_fields zf₂ true _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega' zN oN var₀ var₁ root
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass coll))
    (.conjL (.conjR entries)) (.conjR (.conjR (.conjR entries)))
  have v' := member_at_fields zf₂ true _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega' zN oN var₀ var₁ root
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass sep))
    (.conjL entries) (.conjL (.conjR (.conjR entries)))
  exact SyntaxConstructors.unique zf₂ 3 2 (e w) (SyntaxAtomSyntax.three (s (v 0)) (e i) (p 0)) (e right) (e left) omega' c v'

/-- Match the two witness queries after the domain-membership codes agree. -/
def MatchAt {m : Nat} (Γ : Context m) (env colEnv : Fin 3 → Fin m)
    (w z b a T S raw equation ca CT CS body target : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    ∀ c : Reading Δ 2 ForcingCollectionAntecedent.inner (r ∘ colEnv) (r w) (r z) (r b) (r ca)
      (r CT) (r CS) (r body) (r target),
    ∀ v : Reading Δ 3 pointEquation (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) (r raw) (r equation),
    ∀ p : Reading Δ 0 (rightOf pointEquation) (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) v.rightRaw v.right,
      Derives Δ (.equal v.leftRaw c.leftRaw) → Derives Δ (.equal p.rightRaw (r (env 0))) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (r (colEnv 0)) c.rightRaw) →
      Derives Δ (.equal c.left v.left) → Derives Δ (.equal c.right p.right)


open ForcingExistTailOpening (quantifiedData quantifiedData_rename quantified_output)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

/-- Compare the two actual witness bodies in their lifted assignments. Both
queries below use the same target bound scope and the same empty free list. -/
def AtWitness {m} (Γ : Context m) (w z b a T S ca CT CS first second : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C V : Fin l) (c v : Fin 5 → Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (quantifiedData false (r w) (r CT) (r CS) (r ca) (r z) (r z) (r b) (r first) C c) →
    Derives Δ (quantifiedData false (r w) (r T) (r S) (r a) (r z) (r z) (r b) (r second) V v) →
    Derives Δ (substituted (r w) (c 3) (c 4) (c 1) (r z) (c 2) (r b) (r first) (c 0)) →
    Derives Δ (substituted (r w) (v 3) (c 4) (v 1) (r z) (c 2) (r b) (r second) (v 0)) →
    Derives Δ (.equal (c 0) (v 0))

theorem match_witness {m} {Γ : Context m} (w z b a T S raw equation ca CT CS body target : Fin m)
    (env colEnv : Fin 3 → Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w (colEnv 1) (env 0)))
    (step : AtWitness Γ w z b a T S ca CT CS (colEnv 0) (colEnv 1)) :
    MatchAt Γ env colEnv w z b a T S raw equation ca CT CS body target := by
  intro l Δ r zf move c v p _ sepRaw cHead _
  have hω := of_eq (omega_rename _ r) (move hw)
  have cs := quantified_output zf false _ _ _ _ _ _ _ _ _ _ hω cHead (.conjR (.conjR c.queries))
  have sep := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ sepRaw (.conjR (.conjR p.queries))
  have vs := quantified_output zf false _ _ _ _ _ _ _ _ _ _ hω
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move head)) sep
  let out := Formula.equal c.right p.right
  refine eliminate_objects zf 5 (fun t u => quantifiedData false (t (r w)) (t (r CT)) (t (r CS)) (t (r ca))
    (t (r z)) (t (r z)) (t (r b)) (t (r (colEnv 0))) (t c.right) u) cs out ?_
  intro k Ξ t u zf₁ up collection
  refine eliminate_objects zf₁ 5 (fun s y => quantifiedData false (s (t (r w))) (s (t (r T))) (s (t (r S)))
    (s (t (r a))) (s (t (r z))) (s (t (r z))) (s (t (r b))) (s (t (r (colEnv 1)))) (s (t p.right)) y)
    (of_eq (ForcingExistTailOpening.quantifiedOutput_rename _ _ _ _ _ _ _ _ _ _ t) (up vs)) (out.rename t) ?_
  intro j Ω s y zf₂ send valid
  let e := s ∘ t ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r (s ∘ t))
    (of_eq (rename_comp _ t s) (send (up (move pr))))
  have coll := of_eq (quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ s) (send collection)
  have succs {a₀ t₀ s₀ x q : Fin j} {v₀ : Fin 5 → Fin j}
      (h : Derives Ω (quantifiedData false (e w) t₀ s₀ a₀ (e z) (e z) (e b) x q v₀)) :=
    Derives.conjR (.conjR (SyntaxCodedMixedBinderTyping.input_of_lifted _ _ _ _ _ _ _ _ _ _ _ (.conjL (.conjR h))))
  have width := OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic zf₂).base.extensionality (succs valid) (succs coll)
  have h0 := of_eq (empty_rename _ e) (pass hz)
  have nilAt {a₀ t₀ s₀ x q : Fin j} {v₀ : Fin 5 → Fin j}
      (h : Derives Ω (quantifiedData false (e w) t₀ s₀ a₀ (e z) (e z) (e b) x q v₀)) :=
    StructuralListLengthConstruct.nil_of_empty_length zf₂ (e w) (v₀ 4) (e z)
      (.conjR (.conjL (.conjR (.conjR (.conjR (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
        (.conjR (.conjR h))))))))) h0
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have free := SyntaxForests.unique zf₂ 0 (e w) Fin.elim0 (y 4) (s (u 4)) omega' (nilAt valid) (nilAt coll)
  have normalized := SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ free
    (SyntaxMixedFormulaJudgmentSubst.subst_c _ _ _ _ _ _ _ _ _ _ width (.conjR (.conjR valid)))
  have same := step e (s (t c.right)) (s (t p.right)) (s ∘ u) y zf₂ pass coll valid (.conjR (.conjR coll)) normalized
  exact SyntaxLogicalFields.single_unique zf₂ 10 _ _ _ _ omega'
    (SyntaxMixedFormulaLogicalSubst.single_child 10 _ _ _ _ same (.conjL coll)) (.conjL valid)

private theorem use_operands {m : Nat} {Γ : Context m} (w a b x y q : Fin m)
    (head : Derives Γ (binaryCode 2 w a b q)) (left : Derives Γ (.equal a x)) (right : Derives Γ (.equal b y)) :
    Derives Γ (binaryCode 2 w x y q) := by
  let P := binaryCode 2 w.castSucc (Fin.last m) b.castSucc q.castSucc
  let Q := binaryCode 2 w.castSucc x.castSucc (Fin.last m) q.castSucc
  have atP (k : Fin m) : P.instantiate k = binaryCode 2 w k b q := by
    simp only [P, Formula.instantiate, binaryCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have atQ (k : Fin m) : Q.instantiate k = binaryCode 2 w x k q := by
    simp only [Q, Formula.instantiate, binaryCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (atQ y) (Derives.eqSubst Q right (of_eq (atQ b).symm
    (of_eq (atP x) (Derives.eqSubst P left (of_eq (atP a).symm head)))))

theorem at_equation {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (env colEnv : Fin 3 → Fin m) (w z b a T S raw equation ca CT CS body target G one index : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (inputs : Derives Γ (environmentNat 3 w env))
    (cInputs : Derives Γ (environmentNat 3 w colEnv)) (hg : Derives Γ (formulaCode w G z b))
    (root : Derives Γ (graph pointEquation w env raw)) (cRoot : Derives Γ (graph ForcingCollectionAntecedent.inner w colEnv body))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b raw equation))
    (cQuery : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w CT CS ca z z b body target))
    (positive : Derives Γ (implication test w z b G equation)) (succ_ : Derives Γ (successor one z))
    (prefix_ : Derives Γ (ForcingCollectionPrefix.common w z one index T CT))
    (aligned : MatchAt Γ env colEnv w z b a T S raw equation ca CT CS body target) :
    Derives Γ (implication test w z b G target) := by
  let out := implication test w z b G target
  refine with_reading zf 2 ForcingCollectionAntecedent.inner colEnv w z b ca CT CS body target
    rfl hw cInputs cRoot cQuery out ?_
  intro l Δ r zf₁ lift c
  have hw₁ := of_eq (omega_rename _ r) (lift hw)
  have cn := of_eq (environmentNat_rename _ _ _ r) (lift cInputs)
  have child : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (r (colEnv 0)) c.rightRaw) := by
    let es : Fin 1 → ObjectHorn.Expr 3 := fun _ => .var 0
    have arg : Derives Δ (graph (.var 0) (r w) (r ∘ colEnv) (r (colEnv 0))) :=
      .conjI (.conjL cn) (.eqRefl _)
    exact .impE (.conjL (HornExprConstructor.constructor_iff zf₁ 1 10 es (r w) c.rightRaw (r ∘ colEnv)
      (fun _ => r (colEnv 0)) hw₁ cn (fun _ => arg))) c.rightExpr
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine project_equation zf₁ (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S) (r raw) (r equation) (r target) (r G)
    hw₁ (of_eq (empty_rename _ r) (lift hz)) (of_eq (environmentNat_rename _ _ _ r) (lift inputs))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hg)) (of_eq (graph_rename _ _ _ _ r) (lift root))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift query))
    (of_eq (implication_rename _ _ _ _ _ _ r) (lift positive)) ?_
  intro k Ξ s zf₂ move v p
  let e := s ∘ r
  let coll := c.map s move
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (lift h))
  have sameRaw := HornExprUnique.unique zf₂ (leftOf pointEquation) (e w) v.leftRaw coll.leftRaw (e ∘ env)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (environmentNat_rename _ _ _ e) (pass inputs)) v.leftExpr coll.leftExpr
  have sameLeft := same_membership zf₂ (e ∘ env) (e w) (e z) (e one) (e b) (e index) (e a) (e T) (e S)
    (e ca) (e CT) (e CS) v.leftRaw v.left coll.left (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (successor_rename _ _ e) (pass succ_))
    (of_eq (environmentNat_rename _ _ _ e) (pass inputs)) v.leftExpr (.conjL (.conjR v.queries))
    (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ (eq_symm sameRaw) (.conjL (.conjR coll.queries)))
    (of_eq (ForcingCollectionPrefix.common_rename _ _ _ _ _ _ e) (pass prefix_))
  have sameRight := aligned e zf₂ pass coll v p sameRaw (.conjR p.rightExpr)
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move child)) sameLeft
  exact use_operands _ _ _ _ _ _ (.conjL coll.queries) sameLeft sameRight

/-- At an arbitrary element of the actual ground filter, produce the
original coded implication from filtered membership to product membership. -/
theorem filter_subset_point {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {env : Fin 3 → Fin m} {w z b a T S raw Q G : Fin m}
    (v : Reading Γ 3 pointEquation env w z b a T S raw Q)
    (p : Reading Γ 0 (rightOf pointEquation) env w z b a T S v.rightRaw v.right)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (typed : Derives Γ (formulaCode w Q z b)) (pos : Derives Γ (implication test w z b G Q)) :
    Derives Γ (InternalProofCurry.result test w z b G v.left p.left) := by
  have left := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR v.queries))
  have prod := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR p.queries))
  let out := InternalProofCurry.result test w z b G v.left p.left
  refine eliminate_objects zf 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r G) (r v.left)) (x 0) (r z) (r b)))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingProofContext.and_exists zf w z b G v.left hw hG left)) out ?_
  intro l Δ r x zf₁ move both
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have ty {F : Fin m} (t : Derives Γ (formulaCode w F z b)) := of_eq (formulaCode_rename _ _ _ _ r) (move t)
  have ht := Derives.conjR (.conjR both)
  have node := Derives.conjL (.conjR both)
  have toG := ForcingRelationGuardProof.project zf₁ test false _ _ _ _ _ _ wt zero (ty hG) (ty left) ht node
  have member := ForcingRelationGuardProof.project zf₁ test true _ _ _ _ _ _ wt zero (ty hG) (ty left) ht node
  have atQ := ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ wt zero ht (ty hG) (ty typed)
    toG (of_eq (implication_rename _ _ _ _ _ _ r) (move pos))
  have belongs := ((filter_membership_iff zf₁ (v.map r move) (p.map r move) wt zero ht (ty typed) atQ).mp member).1
  exact of_eq (InternalProofCurry.result_rename _ _ _ _ _ _ _ r).symm
    (InternalProofCurry.from_implication zf₁ test _ _ _ _ _ _ _ wt zero (ty hG) (ty left) (ty prod) node belongs)

/-- The two membership atoms are copied from the original ground Separation template. -/
def subsetPoint : ObjectHorn.Expr 3 :=
  .node (.literal 7) [leftOf pointEquation, leftOf (rightOf pointEquation)]

theorem subset_from_readings {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {env : Fin 3 → Fin m} {w z b a T S raw Q subRaw sub G : Fin m}
    (v : Reading Γ 3 pointEquation env w z b a T S raw Q)
    (p : Reading Γ 0 (rightOf pointEquation) env w z b a T S v.rightRaw v.right)
    (arrow : Reading Γ 2 subsetPoint env w z b a T S subRaw sub)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (inputs : Derives Γ (environmentNat 3 w env))
    (hG : Derives Γ (formulaCode w G z b)) (typed : Derives Γ (formulaCode w Q z b))
    (pos : Derives Γ (implication test w z b G Q)) : Derives Γ (implication test w z b G sub) := by
  have align (expr : ObjectHorn.Expr 3) {x y X Y : Fin m}
      (first : Derives Γ (graph expr w env x)) (second : Derives Γ (graph expr w env y))
      (atFirst : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b x X))
      (atSecond : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b y Y)) :
      Derives Γ (.equal X Y) := by
    have eqn := HornExprUnique.unique zf expr w x y env hw inputs first second
    exact SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ _ _ hw atFirst
      (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ (eq_symm eqn) atSecond)
  have left := align (leftOf pointEquation) arrow.leftExpr v.leftExpr (.conjL (.conjR arrow.queries)) (.conjL (.conjR v.queries))
  have right := align (leftOf (rightOf pointEquation)) arrow.rightExpr p.leftExpr
    (.conjR (.conjR arrow.queries)) (.conjL (.conjR p.queries))
  have ctor := use_operands _ _ _ _ _ _ (.conjL arrow.queries) left right
  let out := implication test w z b G sub
  refine eliminate_objects zf 1 (fun r y => (binaryCode 2 (r w) (r v.left) (r p.left) (y 0)).conj
    (implication test (r w) (r z) (r b) (r G) (y 0))) (filter_subset_point zf v p hw hz hG typed pos) out ?_
  intro l Δ r y zf₁ lift built
  have same := SyntaxConstructors.unique zf₁ 2 7 (r w) (SyntaxAtomSyntax.two (r v.left) (r p.left)) (y 0) (r sub)
    (of_eq (omega_rename _ r) (lift hw)) (.conjL built) (of_eq (binaryCode_rename _ _ _ _ _ r) (lift ctor))
  let F := implication test (r w).castSucc (r z).castSucc (r b).castSucc (r G).castSucc (Fin.last l)
  have atF (i : Fin l) : F.instantiate i = implication test (r w) (r z) (r b) (r G) i := by
    simp only [F, Formula.instantiate, implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm (of_eq (atF _) (.eqSubst F same (of_eq (atF _).symm (.conjR built))))

theorem subset_body_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {env : Fin 3 → Fin m} {w z b a T S raw Q subRaw sub G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (inputs : Derives Γ (environmentNat 3 w env))
    (hG : Derives Γ (formulaCode w G z b)) (src : Derives Γ (graph pointEquation w env raw))
    (dst : Derives Γ (graph subsetPoint w env subRaw))
    (atSrc : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b raw Q))
    (atDst : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a z z b subRaw sub))
    (pos : Derives Γ (implication test w z b G Q)) : Derives Γ (implication test w z b G sub) := by
  let out := implication test w z b G sub
  refine with_reading zf 3 pointEquation env w z b a T S raw Q rfl hw inputs src atSrc out ?_
  intro l Δ r zf₁ move v
  refine with_reading zf₁ 0 (rightOf pointEquation) (r ∘ env) (r w) (r z) (r b) (r a) (r T) (r S)
    v.rightRaw v.right rfl (of_eq (omega_rename _ r) (move hw))
    (of_eq (environmentNat_rename _ _ _ r) (move inputs)) v.rightExpr (.conjR (.conjR v.queries)) (out.rename r) ?_
  intro k Θ s zf₂ lift pair
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine with_reading zf₂ 2 subsetPoint (e ∘ env) (e w) (e z) (e b) (e a) (e T) (e S)
    (e subRaw) (e sub) rfl (of_eq (omega_rename _ e) (pass hw))
    (of_eq (environmentNat_rename _ _ _ e) (pass inputs)) (of_eq (graph_rename _ _ _ _ e) (pass dst))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atDst)) (out.rename e) ?_
  intro d Λ t zf₃ carry arrow
  let f := t ∘ e
  have keep {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J e t) (carry (pass h))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ f).symm
  exact subset_from_readings zf₃ ((v.map s lift).map t carry) (pair.map t carry) arrow
    (of_eq (omega_rename _ f) (keep hw)) (of_eq (empty_rename _ f) (keep hz))
    (of_eq (environmentNat_rename _ _ _ f) (keep inputs)) (of_eq (formulaCode_rename _ _ _ _ f) (keep hG))
    (of_eq (formulaCode_rename _ _ _ _ f) (keep (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atSrc)))
    (of_eq (implication_rename _ _ _ _ _ _ f) (keep pos))

end PPAC.Migration.ForcingCollectionPoint
