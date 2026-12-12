import PPAC.Migration.Internal.LogicalOriginalNodeSyntax

/-! 原27个实际Shape节点与已验收节点逐一传输，最后拼接准确原表。 -/
namespace PPAC.Migration.Internal.LogicalOriginalNodes
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open YesMetaZFC.Automation

open Lean Elab Command LogicalPatternFamily

private theorem same_queries {m} {Γ : Source.Context m} {p q : Source.Formula m} (e : p = q) :
    Derives Γ (p.iff q) := by
  subst q
  exact SyntaxTypeLocalTransfer.iff_refl _

/-- Static rows share the same object proof under all original witnesses and guards. -/
elab "derive_original_static_nodes" : command => do
  for e in (← liftTermElabM (liftM entries)) do
    let some flag := e.isTerm | continue
    let rule := e.rule
    let n := numeral (e.arity-1)
    let arity := numeral e.arity
    let isTerm ← liftMacroM (boolTerm flag)
    let bundle := e.staticName "_actual_list_bundle"
    let name := e.localName "_iff"
    elabCommand (← `(command| theorem $name {m} {Γ : Source.Context m} (w row : Fin m) :
      Derives Γ ((LogicalOriginalNodeSyntax.node $rule w row).iff (LogicalStaticNodeSyntax.node $n $isTerm ($rule).head w row)) := by
      apply AtomicFieldCongruence.row $arity [_, _, _]
      exact same_queries ($bundle (old $arity w) (slot $arity))))

derive_original_static_nodes

theorem rule20_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.node ObjectLogicalAxiom.rule20 w row).iff (LogicalInstantiateNodeSyntax.node4 true w row)) := by
  apply AtomicFieldCongruence.row 4 [_, _, _]
  exact LogicalOriginalQueryBundles.original_bundle20_iff _ _

theorem rule21_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.node ObjectLogicalAxiom.rule21 w row).iff (LogicalAbstractNodeSyntax.node21 w row)) := by
  apply AtomicFieldCongruence.row 5 [_, _, _]
  exact LogicalAbstractQueryList.original_bundle21_iff _ _

theorem rule23_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.node ObjectLogicalAxiom.rule23 w row).iff (LogicalInstantiateNodeSyntax.node4 false w row)) := by
  apply AtomicFieldCongruence.row 4 [_, _, _]
  exact LogicalOriginalQueryBundles.original_bundle23_iff _ _

theorem rule24_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.node ObjectLogicalAxiom.rule24 w row).iff (LogicalAbstractNodeSyntax.node24 w row)) := by
  apply AtomicFieldCongruence.row 4 [_, _, _]
  exact LogicalAbstractQueryList.original_bundle24_iff _ _

theorem rule25_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.node ObjectLogicalAxiom.rule25 w row).iff (LogicalInstantiateNodeSyntax.node6 w row)) := by
  apply AtomicFieldCongruence.row 6 [_, _, _]
  exact LogicalOriginalQueryBundles.original_bundle25_iff _ _

/-- Fold the already-derived row equivalences in the very same order as the source shape list. -/
elab "compare_original_nodes " w:term:max row:term:max : term => do
  let mut proof ← `(term| SyntaxTypeLocalTransfer.iff_refl Formula.bot)
  for e in (← entries).reverse do
    let law := e.localName "_iff"
    proof ← `(term| SyntaxTypeLocalTransfer.disj_congr ($law $w $row) $proof)
  Term.elabTerm proof none

theorem raw_table_iff {m} {Γ : Context m} (w row : Fin m) :
    Derives Γ ((LogicalOriginalNodeSyntax.table w row).iff (LogicalAllPatterns.node w row)) :=
  compare_original_nodes w row

theorem table_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z row : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ ((LogicalOriginalNodeSyntax.table w row).iff (LogicalAllPatterns.specification w z row)) :=
  SyntaxTypeLocalTransfer.iff_trans (raw_table_iff w row) (LogicalAllPatterns.node_iff hZ w z row hw hz)

end PPAC.Migration.Internal.LogicalOriginalNodes
