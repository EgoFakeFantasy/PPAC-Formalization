import PPAC.Migration.ForcingUniversalTransfer
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingCollectionAntecedent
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
theorem biconditional_direction {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (back : Bool)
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
  move_facts lift with [hn => hn' : environmentNat_rename, hw => hω, hz => h0 : empty_rename]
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
  move_facts lift with [eqn => eqn' : binaryCode_rename, arr => arr' : binaryCode_rename]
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


open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree)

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
  move_facts lift with [hz => h0 : empty_rename, num => oneN : SyntaxNumeralSyntax.numeral_rename]
  have zeroVar := OriginalQuotationVariableFields.variable_of_tree zf₁ true 0 (r w) (r z) (v 1) hω h0 (quoted 1)
  have oneVar := OriginalQuotationVariableFields.variable_of_tree zf₁ true k (r w) (r numeral) (v 2) hω oneN (quoted 2)
  have symbol := OriginalQuotationNodeFields.tree_to_constructor zf₁ 0 [] (r w) (v 0) Fin.elim0 hω (.eqRefl _) (quoted 0)
  exact use r v zf₁ lift symbol zeroVar oneVar head



end PPAC.Migration.ForcingCollectionPoint
