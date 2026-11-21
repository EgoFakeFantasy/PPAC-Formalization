import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.Internal.HornExprConstructor
import PPAC.Migration.Internal.HornExprExistence

namespace PPAC.Migration.ForcingCollectionAntecedent
open Source SourceAlgebra SourceLogic Internal HornBinderRules
open OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeProofQuotation (eliminate_objects)
open YesMetaZFC.Automation.ObjectHorn (Expr)

def body : Expr 3 :=
  match SchemaAxiomAssembly.coreProgram true with
  | .node _ [e] => e
  | e => e

def left : Expr 3 :=
  match body with
  | .node _ [a, _] => a
  | e => e

def right : Expr 3 :=
  match body with
  | .node _ [_, b] => b
  | e => e

def inner : Expr 3 :=
  match left with
  | .node _ [u] => u
  | e => e

/-- Open the source body graph supplied to the Collection parent-name callback. -/
theorem with_edges {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w first second code : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (hg : Derives Γ (graph body w (ForcingSchemaSeparation.ParentInputs first second) code))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A B U : Fin l),
      ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (graph left (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second)) A) →
      Derives Δ (graph right (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second)) B) →
      Derives Δ (graph inner (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second)) U) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) A B (r code)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) U A) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let env := ForcingSchemaSeparation.ParentInputs first second
  refine eliminate_objects hZ 1 (fun r v =>
    (Formula.mem (v 0) (r w)).conj (graph left (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value hZ left w env hw hn) out ?_
  intro l Δ r a zf carry ha
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have hn₁ := of_eq (environmentNat_rename 3 w env r) (carry hn)
  refine eliminate_objects zf 1 (fun s v =>
    (Formula.mem (v 0) (s (r w))).conj (graph right (s (r w)) (s ∘ r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf right (r w) (r ∘ env) hw₁ hn₁) (out.rename r) ?_
  intro k Ξ s b zf₂ move hb
  let e := s ∘ r
  have hw₂ := of_eq (omega_rename (r w) s) (move hw₁)
  have hn₂ := of_eq (environmentNat_rename 3 (r w) (r ∘ env) s) (move hn₁)
  refine eliminate_objects zf₂ 1 (fun t v =>
    (Formula.mem (v 0) (t (e w))).conj (graph inner (t (e w)) (t ∘ e ∘ env) (v 0)))
    (HornExprExistence.exists_value zf₂ inner (e w) (e ∘ env) hw₂ hn₂)
    ((out.rename r).rename s) ?_
  intro j Θ t u zf₃ lift hu
  let p := t ∘ e
  have pass {F : Formula m} (h : Derives Γ F) : Derives Θ (F.rename p) :=
    of_eq (rename_comp F e t) (lift (of_eq (rename_comp F r s) (move (carry h))))
  let A := t (s (a 0))
  let B := t (b 0)
  have hA : Derives Θ (graph left (p w) (p ∘ env) A) :=
    of_eq (graph_rename _ _ _ _ t) (lift (of_eq (graph_rename _ _ _ _ s) (move (.conjR ha))))
  have hB : Derives Θ (graph right (p w) (p ∘ env) B) :=
    of_eq (graph_rename _ _ _ _ t) (lift (.conjR hb))
  have hU : Derives Θ (graph inner (p w) (p ∘ env) (u 0)) := .conjR hu
  have hW := of_eq (omega_rename w p) (pass hw)
  have hN := of_eq (environmentNat_rename 3 w env p) (pass hn)
  let children : Fin 2 → Expr 3 := fun i => if i.val = 0 then left else right
  have hbShape : body = .node (.literal 7) (List.ofFn children) := rfl
  have haShape : left = .node (.literal 9) (List.ofFn (fun _ : Fin 1 => inner)) := rfl
  have hChildren (i : Fin 2) :
      Derives Θ (graph (children i) (p w) (p ∘ env) (SyntaxAtomSyntax.two A B i)) := by
    exact Fin.cases hA (fun n => Fin.cases hB (fun j => Fin.elim0 j) n) i
  have parent := of_eq (graph_rename body w code env p) (pass hg)
  have binary : Derives Θ (SyntaxLogicalSyntax.binaryCode 2 (p w) A B (p code)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₃ 2 7 children
      (p w) (p code) (p ∘ env) (SyntaxAtomSyntax.two A B) hW hN hChildren))
      (of_eq (congrArg (fun x => graph x (p w) (p ∘ env) (p code)) hbShape) parent)
  have unary : Derives Θ (SyntaxLogicalSyntax.singleCode 9 (p w) (u 0) A) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₃ 1 9 (fun _ => inner)
      (p w) A (p ∘ env) (fun _ => u 0) hW hN (fun _ => hU)))
      (of_eq (congrArg (fun x => graph x (p w) (p ∘ env) A) haShape) hA)
  have mapEnv : p ∘ env = ForcingSchemaSeparation.ParentInputs (p first) (p second) :=
    ForcingSchemaSeparation.parentInputs_map first second p
  rw [mapEnv] at hA hB hU
  exact of_eq (rename_comp (out.rename r) s t).symm
    (by
      have done := use p A B (u 0) zf₃ pass hA hB hU binary unary
      exact of_eq (rename_comp out r (t ∘ s)).symm done)

def memberTest : Expr 3 :=
  match inner with
  | .node _ [e, _] => e
  | e => e

/-- Read the literal left test and the existential over hole zero from the
source antecedent, retaining the original first matrix as its child. -/
theorem with_seed_operands {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w first second U : Fin m} (hw : Derives Γ (omega w))
    (hn : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (src : Derives Γ (graph inner w (ForcingSchemaSeparation.ParentInputs first second) U))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (test exCode : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (graph memberTest (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second)) test) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) test exCode (r U)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (r first) exCode) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let env := ForcingSchemaSeparation.ParentInputs first second
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj (graph memberTest (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf memberTest w env hw hn) out ?_
  intro l Δ r t zf₁ move test
  let args : Fin 1 → Fin l := fun _ => r first
  have omega := of_eq (omega_rename _ r) (move hw)
  have firstNat : Derives Δ (.mem (r first) (r w)) := move (.conjL hn)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (SyntaxLogicalSyntax.singleCode 10 (s (r w)) (s (r first)) (v 0)))
    (SyntaxConstructors.exists_constructor zf₁ 1 10 (r w) args omega
      (SyntaxForestSyntax.intro_inputs 1 (r w) args (fun _ => firstNat))) (out.rename r) ?_
  intro k Ξ s v zf₂ up exNode
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have natural := of_eq (environmentNat_rename _ _ _ e) (pass hn)
  let existsMatrix : Expr 3 := .node (.literal 10) [.var 0]
  have atVar : Derives Ξ (graph (.var 0) (e w) (e ∘ env) (e first)) := .conjI (up firstNat) (.eqRefl _)
  have atEx : Derives Ξ (graph existsMatrix (e w) (e ∘ env) (v 0)) :=
    .impE (.conjR (HornExprConstructor.constructor_iff zf₂ 1 10 (fun _ => .var 0) (e w) (v 0) (e ∘ env)
      (fun _ => e first) hω natural (fun _ => atVar))) (.conjR exNode)
  let children : Fin 2 → Expr 3 := Fin.cases memberTest (fun _ => existsMatrix)
  have atTest : Derives Ξ (graph memberTest (e w) (e ∘ env) (s (t 0))) :=
    of_eq (graph_rename _ _ _ _ s) (up (.conjR test))
  have hg (i : Fin 2) : Derives Ξ (graph (children i) (e w) (e ∘ env) (SyntaxAtomSyntax.two (s (t 0)) (v 0) i)) := by
    exact Fin.cases atTest (fun j => Fin.cases atEx (fun n => Fin.elim0 n) j) i
  have shape : inner = .node (.literal 7) (List.ofFn children) := rfl
  have entire := of_eq (graph_rename _ _ _ _ e) (pass src)
  have binary : Derives Ξ (SyntaxLogicalSyntax.binaryCode 2 (e w) (s (t 0)) (v 0) (e U)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₂ 2 7 children (e w) (e U) (e ∘ env)
      (SyntaxAtomSyntax.two (s (t 0)) (v 0)) hω natural hg))
      (of_eq (congrArg (fun expr => graph expr (e w) (e ∘ env) (e U)) shape) entire)
  rw [show e ∘ env = ForcingSchemaSeparation.ParentInputs (e first) (e second) from
    ForcingSchemaSeparation.parentInputs_map first second e] at atTest
  exact of_eq (rename_comp out r s).symm (use e (s (t 0)) (v 0) zf₂ pass atTest binary (.conjR exNode))

def children {m} (w first second src A B U : Fin m) : Formula m :=
  let params := ForcingSchemaSeparation.ParentInputs first second
  (graph left w params A).conj ((graph right w params B).conj
    ((graph inner w params U).conj ((SyntaxLogicalSyntax.binaryCode 2 w A B src).conj
      (SyntaxLogicalSyntax.singleCode 9 w U A))))

def parts {m} (w first second src : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 3 (children (HornBinderSyntax.old 3 w) (HornBinderSyntax.old 3 first)
    (HornBinderSyntax.old 3 second) (HornBinderSyntax.old 3 src)
    (HornBinderSyntax.slot 3 0) (HornBinderSyntax.slot 3 1) (HornBinderSyntax.slot 3 2))

theorem children_rename {m l} (w first second src A B U : Fin m) (r : Fin m → Fin l) :
    (children w first second src A B U).rename r =
      children (r w) (r first) (r second) (r src) (r A) (r B) (r U) := by
  simp only [children, Formula.rename, graph_rename, SyntaxLogicalSyntax.binaryCode_rename,
    SyntaxLogicalSyntax.singleCode_rename]
  rw [← ForcingSchemaSeparation.parentInputs_map first second r]
  rfl

theorem parts_rename {m l} (w first second src : Fin m) (r : Fin m → Fin l) :
    (parts w first second src).rename r = parts (r w) (r first) (r second) (r src) := by
  simp only [parts, HornBinderSyntax.existsMany_rename, children_rename,
    HornBinderSyntax.lift_old, HornBinderSyntax.lift_slot]

theorem at_parent {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w first second src : Fin m)
    (hw : Derives Γ (omega w))
    (hn : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (hg : Derives Γ (graph body w (ForcingSchemaSeparation.ParentInputs first second) src)) :
    Derives Γ (parts w first second src) := by
  refine with_edges hZ w first second src hw hn hg _ ?_
  intro l Δ r A B U zf move hA hB hU binary unary
  rw [parts_rename]
  let args : Fin 3 → Fin l := Fin.cases A (SyntaxAtomSyntax.two B U)
  apply HornBinderRules.intro_many 3 _ args
  exact of_eq (by simp only [children_rename, HornBinderSyntax.assign_old, HornBinderSyntax.assign_slot]; rfl)
    (show Derives Δ (children (r w) (r first) (r second) (r src) A B U) from
      .conjI hA (.conjI hB (.conjI hU (.conjI binary unary))))

open HornBinderSyntax

/-- Original operand and compiler reads along the antecedent
∀x (x ∈ σ → ∃η φ₁). The last read is at the original first matrix. -/
def initialFields {k m} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a a₁ a₂ first second src pinned : Fin m) (v : Fin 11 → Fin m) : Formula m :=
  let compiled := ForcingCodeRecursion.compiled R H w z f j
  (children w first second src (v 0) (v 1) (v 2)).conj
    ((graph memberTest w (ForcingSchemaSeparation.ParentInputs first second) (v 3)).conj
    ((SyntaxLogicalSyntax.binaryCode 2 w (v 3) (v 4) (v 2)).conj
    ((SyntaxLogicalSyntax.singleCode 10 w first (v 4)).conj
    ((compiled a (v 0) (v 5)).conj ((compiled a (v 1) (v 6)).conj
    ((compiled a₁ (v 2) (v 7)).conj ((compiled a₁ (v 3) (v 8)).conj
    ((compiled a₁ (v 4) (v 9)).conj ((compiled a₂ first (v 10)).conj (.equal (v 10) pinned))))))))))

theorem initialFields_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a a₁ a₂ first second src pinned : Fin m) (v : Fin 11 → Fin m) (r : Fin m → Fin l) :
    (initialFields R H w z f j a a₁ a₂ first second src pinned v).rename r =
      initialFields R H (r w) (r z) (r f) (r j) (r a) (r a₁) (r a₂) (r first) (r second) (r src) (r pinned) (r ∘ v) := by
  simp only [initialFields, Formula.rename, children_rename, graph_rename, ForcingSchemaSeparation.parentInputs_map,
    SyntaxLogicalSyntax.binaryCode_rename, SyntaxLogicalSyntax.singleCode_rename, ForcingCodeRecursion.compiled_rename, Function.comp_apply]
  rw [← ForcingSchemaSeparation.parentInputs_map first second r]
  rfl

def initialReads {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a a₁ a₂ first second src pinned : Fin m) : Formula m :=
  existsMany 11 (initialFields R H (old 11 w) (old 11 z) (old 11 f) (old 11 j) (old 11 a) (old 11 a₁)
    (old 11 a₂) (old 11 first) (old 11 second) (old 11 src) (old 11 pinned) (slot 11))

theorem initialReads_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a a₁ a₂ first second src pinned : Fin m)
    (r : Fin m → Fin l) : (initialReads R H w z f j a a₁ a₂ first second src pinned).rename r =
      initialReads R H (r w) (r z) (r f) (r j) (r a) (r a₁) (r a₂) (r first) (r second) (r src) (r pinned) := by
  have slots : lift 11 r ∘ slot 11 = slot 11 := funext (lift_slot 11 r)
  simp only [initialReads, existsMany_rename, initialFields_rename, lift_old, slots]

private theorem initial_compilations {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j a a₁ a₂ a₃ a₄ first second src X pinned A B U mem exCode : Fin m} (hw : Derives Γ (omega w))
    (s₁ : Derives Γ (successor a₁ a)) (s₂ : Derives Γ (successor a₂ a₁))
    (s₃ : Derives Γ (successor a₃ a₂)) (s₄ : Derives Γ (successor a₄ a₃))
    (hnFirst : Derives Γ (.mem first w)) (shape : Derives Γ (children w first second src A B U))
    (test : Derives Γ (graph memberTest w (ForcingSchemaSeparation.ParentInputs first second) mem))
    (innerNode : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w mem exCode U))
    (seed : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w first exCode))
    (parent : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a src X))
    (expected : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a₂ first pinned)) :
    Derives Γ (initialReads R H w z f j a a₁ a₂ first second src pinned) := by
  let out := initialReads R H w z f j a a₁ a₂ first second src pinned
  let atoms := ForcingAtomCode.originalTemplates R
  have parentNode := Derives.conjL (.conjR (.conjR (.conjR shape)))
  have allNode := Derives.conjR (.conjR (.conjR (.conjR shape)))
  have binaryOrd {x y n : Fin m} (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w x y n)) :=
    NaturalOrderBasic.ordinal zf w n hw (SyntaxNodeInjective.constructor_range zf 2 7 w (SyntaxAtomSyntax.two x y) n hw hc)
  have unaryOrd {tag : Nat} {x n : Fin m} (hc : Derives Γ (SyntaxLogicalSyntax.singleCode tag w x n)) :=
    NaturalOrderBasic.ordinal zf w n hw (SyntaxNodeInjective.constructor_range zf 1 tag w (fun _ => x) n hw hc)
  refine ForcingCodeBinary.with_compiled_childrenFor atoms zf 2 R H _ _ _ _ _ _ _ _ _ _ _ _ hw (binaryOrd parentNode)
    s₁ s₂ s₃ parentNode parent out ?_
  intro l Δ r leftPos rightPos zf₁ move _ leftRead rightRead _
  refine ForcingCodeUnary.with_compiled_childFor atoms zf₁ 1 R H _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ r) (move hw)) (of_eq (OrdinalSyntax.ordinal_rename _ r) (move (unaryOrd allNode)))
    (of_eq (successor_rename _ _ r) (move s₁)) (of_eq (successor_rename _ _ r) (move s₂))
    (of_eq (successor_rename _ _ r) (move s₃)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move allNode))
    leftRead (out.rename r) ?_
  intro n Ξ s bodyPos zf₂ up _ bodyRead _
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingCodeBinary.with_compiled_childrenFor atoms zf₂ 2 R H _ _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (OrdinalSyntax.ordinal_rename _ e) (pass (binaryOrd innerNode)))
    (of_eq (successor_rename _ _ e) (pass s₂)) (of_eq (successor_rename _ _ e) (pass s₃))
    (of_eq (successor_rename _ _ e) (pass s₄)) (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ e) (pass innerNode))
    bodyRead (out.rename e) ?_
  intro n₁ Θ t memPos exPos zf₃ step _ memRead exRead _
  let u := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (step (pass pr))
  apply of_eq (rename_comp out e t).symm
  refine ForcingCodeUnary.with_compiled_childFor atoms zf₃ 2 R H _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ u) (keep hw)) (of_eq (OrdinalSyntax.ordinal_rename _ u) (keep (unaryOrd seed)))
    (of_eq (successor_rename _ _ u) (keep s₂)) (of_eq (successor_rename _ _ u) (keep s₃))
    (of_eq (successor_rename _ _ u) (keep s₄)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep seed))
    exRead (out.rename u) ?_
  intro n₂ Ω h matrixPos zf₄ descend _ matrixRead _
  let ρ := h ∘ u
  have carry {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F u h) (descend (keep pr))
  have level₂ {F : Formula n} (pr : Derives Ξ F) := of_eq (rename_comp F t h) (descend (step pr))
  have level₁ {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s (h ∘ t)) (level₂ (up pr))
  apply of_eq (rename_comp out u h).symm
  rw [show out = initialReads R H w z f j a a₁ a₂ first second src pinned from rfl, initialReads_rename]
  let fields : Fin 11 → Fin n₂ := fun i => match i.val with
    | 0 => ρ A | 1 => ρ B | 2 => ρ U | 3 => ρ mem | 4 => ρ exCode
    | 5 => h (t (s leftPos)) | 6 => h (t (s rightPos)) | 7 => h (t bodyPos)
    | 8 => h memPos | 9 => h exPos | _ => matrixPos
  apply HornBinderRules.intro_many 11 _ fields
  have slots : assign 11 fields ∘ slot 11 = fields := funext (assign_slot 11 fields)
  rw [initialFields_rename]
  simp only [assign_old, slots]
  have testHere : Derives Ω (graph memberTest (ρ w) (ForcingSchemaSeparation.ParentInputs (ρ first) (ρ second)) (ρ mem)) := by
    rw [← ForcingSchemaSeparation.parentInputs_map first second ρ]
    exact of_eq (graph_rename _ _ _ _ ρ) (carry test)
  have same := ForcingCodeUnique.unique zf₄ R H (ρ w) (ρ z) (ρ f) (ρ j) (ρ a₂) (ρ first) matrixPos (ρ pinned)
    (of_eq (omega_rename _ ρ) (carry hw)) (carry hnFirst)
    matrixRead (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ ρ) (carry expected))
  exact .conjI (of_eq (children_rename _ _ _ _ _ _ _ ρ) (carry shape)) (.conjI testHere
    (.conjI (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ ρ) (carry innerNode))
    (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ ρ) (carry seed))
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ (h ∘ t ∘ s)) (level₁ leftRead))
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ (h ∘ t ∘ s)) (level₁ rightRead))
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ (h ∘ t)) (level₂ bodyRead))
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ h) (descend memRead))
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ h) (descend exRead)) (.conjI matrixRead same)))))))))

theorem read_initial {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j a a₁ a₂ first second src X pinned : Fin m} (hw : Derives Γ (omega w))
    (s₁ : Derives Γ (successor a₁ a)) (s₂ : Derives Γ (successor a₂ a₁))
    (hn : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (source : Derives Γ (parts w first second src))
    (parent : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a src X))
    (expected : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a₂ first pinned)) :
    Derives Γ (initialReads R H w z f j a a₁ a₂ first second src pinned) := by
  let out := initialReads R H w z f j a a₁ a₂ first second src pinned
  have aNat := Derives.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ (ForcingCodeRecursion.target_type R H _ _ _ _ _ _ _ parent)))
  have member {x y : Fin m} (hx : Derives Γ (.mem x w)) (succ_ : Derives Γ (successor y x)) :=
    OmegaStructureAlgebra.successor_member w y x (ZFContext.arithmetic zf).base.extensionality hw hx succ_
  have n₂ := member (member aNat s₁) s₂
  refine InternalProofTemplates.eliminate_successor zf w a₂ hw n₂ out ?_
  intro l Δ r a₃ zf₁ move next
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have n₃ := OmegaStructureAlgebra.successor_member (r w) a₃ (r a₂) (ZFContext.arithmetic zf₁).base.extensionality hw₁ (move n₂) next
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) a₃ hw₁ n₃ (out.rename r) ?_
  intro n Ξ s a₄ zf₂ up last_
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 3 (fun t v => children (t (e w)) (t (e first)) (t (e second)) (t (e src)) (v 0) (v 1) (v 2))
    (of_eq (parts_rename _ _ _ _ e) (pass source)) (out.rename e) ?_
  intro n₁ Θ t v zf₃ step shape
  let u := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (step (pass pr))
  have natural : Derives Θ (environmentNat 3 (u w) (ForcingSchemaSeparation.ParentInputs (u first) (u second))) :=
    of_eq (by rw [environmentNat_rename, ← ForcingSchemaSeparation.parentInputs_map first second u]; rfl) (keep hn)
  apply of_eq (rename_comp out e t).symm
  refine with_seed_operands zf₃ (of_eq (omega_rename _ u) (keep hw)) natural (.conjL (.conjR (.conjR shape))) (out.rename u) ?_
  intro n₂ Ω h M Ex zf₄ descend memberAt binary unary
  let ρ := h ∘ u
  have carry {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F u h) (descend (keep pr))
  have fromNext {F : Formula n} (pr : Derives Ξ F) := of_eq (rename_comp F t h) (descend (step pr))
  apply of_eq (rename_comp out u h).symm
  apply of_eq (initialReads_rename _ _ _ _ _ _ _ _ _ _ _ _ _ ρ).symm
  exact initial_compilations zf₄ R H (of_eq (omega_rename _ ρ) (carry hw))
    (of_eq (successor_rename _ _ ρ) (carry s₁)) (of_eq (successor_rename _ _ ρ) (carry s₂))
    (of_eq (successor_rename _ _ (h ∘ t ∘ s)) (of_eq (rename_comp _ s (h ∘ t)) (fromNext (up next))))
    (of_eq (successor_rename _ _ (h ∘ t)) (fromNext last_)) (carry (.conjL hn)) (of_eq (children_rename _ _ _ _ _ _ _ h) (descend shape))
    memberAt binary unary (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ ρ) (carry parent))
    (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ ρ) (carry expected))

end PPAC.Migration.ForcingCollectionAntecedent
