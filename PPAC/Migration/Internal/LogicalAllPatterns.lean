import PPAC.Migration.Internal.FiniteDisjunction
import PPAC.Migration.Internal.LogicalAbstractNode
import PPAC.Migration.Internal.LogicalStaticPatterns
import PPAC.Migration.Internal.LogicalInstantiateNode

/-! The two original disjunctions and their proof use the same ordered list of rules. -/
namespace PPAC.Migration.Internal.LogicalAllPatterns
open Source SourceAlgebra SourceLogic OmegaSyntax
open YesMetaZFC.Automation
open Lean Elab LogicalPatternFamily

private structure CheckedPattern where
  raw : {m : Nat} → Fin m → Fin m → Formula m
  spec : {m : Nat} → Fin m → Fin m → Fin m → Formula m
  correct : ∀ {m} {Γ : Context m}, ZFContext.Evidence Γ → ∀ (w z row : Fin m),
    Derives Γ (omega w) → Derives Γ (empty z) → Derives Γ ((raw w row).iff (spec w z row))

private def staticPattern {n} (isTerm : Bool) (head : ObjectHorn.Expr (n+1))
    (numeric : LogicalStaticNodeSyntax.NumericHead n) (covers : ∀ i, i ∈ head.variables)
    (correct : ∀ {m} {Γ : Context m}, ZFContext.Evidence Γ → ∀ (w row : Fin m) (env : Fin (n+1) → Fin m),
      Derives Γ (omega w) → Derives Γ (HornExprSyntax.environmentNat (n+1) w env) →
        Derives Γ ((HornExprSyntax.graph head w env row).iff (numeric w row env))) : CheckedPattern where
  raw := fun {_} w row => LogicalStaticNodeSyntax.node n isTerm head w row
  spec := fun {_} w z row => LogicalStaticNodeSyntax.normalized n isTerm numeric w z row
  correct := fun {_ _} hz w z row hw he =>
    LogicalStaticNode.normalized_node_iff hz n isTerm head numeric covers (@correct) w z row hw he

/-- The five rules with transformations keep their individual query and proof.
    Every static rule takes its normalizer from the module for that original head. -/
private def checkedEntry (e : Entry) : Term.TermElabM Lean.Term := do
  if let some flag := e.isTerm then
    let isTerm ← liftMacroM (boolTerm flag)
    let rule := e.rule
    let numeric := e.headName "normalized"
    let covers := e.staticName "_head_variables"
    let correct := e.headName "head_iff"
    return ← `(term| staticPattern $isTerm ($rule).head (@$numeric) $covers (@$correct))
  match e.index with
  | 20 | 23 =>
    let binder ← liftMacroM (boolTerm (e.index == 20))
    `(term| ⟨LogicalInstantiateNodeSyntax.node4 $binder, LogicalInstantiateNodeSyntax.normalized4 $binder,
      fun hz => LogicalInstantiateNode.normalized_node4_iff hz $binder⟩)
  | 21 => `(term| ⟨@LogicalAbstractNodeSyntax.node21, @LogicalAbstractNodeSyntax.normalized21,
      @LogicalAbstractNode.normalized_node21_iff⟩)
  | 24 => `(term| ⟨@LogicalAbstractNodeSyntax.node24, @LogicalAbstractNodeSyntax.normalized24,
      @LogicalAbstractNode.normalized_node24_iff⟩)
  | 25 => `(term| ⟨@LogicalInstantiateNodeSyntax.node6, @LogicalInstantiateNodeSyntax.normalized6,
      @LogicalInstantiateNode.normalized_node6_iff⟩)
  | _ => throwError "no normalization proof for the nonstatic queries in {e.rule}"

elab "checked_logical_patterns%" : term => do
  let mut xs ← `(term| [])
  for e in (← entries).reverse do
    let checked ← checkedEntry e
    xs ← `(term| $checked :: $xs)
  Term.elabTerm xs (some (← Term.elabType (← `(term| List CheckedPattern))))

private def patterns : List CheckedPattern := checked_logical_patterns%

def patternNodes {m} (w row : Fin m) : List (Formula m) := patterns.map fun p => p.raw w row

def patternSpecifications {m} (w z row : Fin m) : List (Formula m) := patterns.map fun p => p.spec w z row

def node {m} (w row : Fin m) : Formula m := disjoin (patternNodes w row)

def specification {m} (w z row : Fin m) : Formula m := disjoin (patternSpecifications w z row)

private theorem disjoin_patterns {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z row : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ps : List CheckedPattern) :
    Derives Γ ((disjoin (ps.map fun p => p.raw w row)).iff (disjoin (ps.map fun p => p.spec w z row))) := by
  induction ps with
  | nil => exact SyntaxTypeLocalTransfer.iff_refl Formula.bot
  | cons p _ ih => exact SyntaxTypeLocalTransfer.disj_congr (p.correct hZ w z row hw hz) ih

theorem node_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z row : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ ((node w row).iff (specification w z row)) :=
  disjoin_patterns hZ w z row hw hz patterns

end PPAC.Migration.Internal.LogicalAllPatterns
