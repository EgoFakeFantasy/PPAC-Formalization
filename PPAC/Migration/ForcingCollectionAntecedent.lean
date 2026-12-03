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
  move_facts carry with [hw => hw₁, hn => hn₁ : environmentNat_rename]
  refine eliminate_objects zf 1 (fun s v =>
    (Formula.mem (v 0) (s (r w))).conj (graph right (s (r w)) (s ∘ r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf right (r w) (r ∘ env) hw₁ hn₁) (out.rename r) ?_
  intro k Ξ s b zf₂ move hb
  let e := s ∘ r
  move_facts move with [hw₁ => hw₂, hn₁ => hn₂ : environmentNat_rename]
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

def children {m} (w first second src A B U : Fin m) : Formula m :=
  let params := ForcingSchemaSeparation.ParentInputs first second
  (graph left w params A).conj ((graph right w params B).conj
    ((graph inner w params U).conj ((SyntaxLogicalSyntax.binaryCode 2 w A B src).conj
      (SyntaxLogicalSyntax.singleCode 9 w U A))))

def parts {m} (w first second src : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 3 (children (HornBinderSyntax.old 3 w) (HornBinderSyntax.old 3 first)
    (HornBinderSyntax.old 3 second) (HornBinderSyntax.old 3 src)
    (HornBinderSyntax.slot 3 0) (HornBinderSyntax.slot 3 1) (HornBinderSyntax.slot 3 2))

derive_rename children {m l} (w first second src A B U : Fin m) (r : Fin m → Fin l) by
  simp only [children, Formula.rename, graph_rename, SyntaxLogicalSyntax.binaryCode_rename,
    SyntaxLogicalSyntax.singleCode_rename]
  rw [← ForcingSchemaSeparation.parentInputs_map first second r]
  rfl


end PPAC.Migration.ForcingCollectionAntecedent
