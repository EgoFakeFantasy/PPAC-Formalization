import PPAC.Migration.Internal.LogicalPatternFamily
import PPAC.Migration.Internal.LogicalStaticNode
import PPAC.Migration.Internal.LogicalRuleStandardHeads

/-! The public per-rule certificates specialize the original static query theorem.
    The kernel checks both the actual list equality and the head-variable coverage. -/
namespace PPAC.Migration.Internal.LogicalStaticPatterns
open Lean Elab Command LogicalPatternFamily

elab "derive_static_query_certificates" : command => do
  for e in (← liftTermElabM (liftM entries)) do
    let some flag := e.isTerm | continue
    let rule := e.rule
    let n := numeral (e.arity-1)
    let arity := numeral e.arity
    let isTerm ← liftMacroM (boolTerm flag)
    let queries := e.localName "_queries"
    let varsName := e.localName "_head_variables"
    let bundle := e.localName "_actual_list_bundle"
    elabCommand (← `(command| theorem $queries :
      ($rule).queries = LogicalStaticQueries.originalQueries $n $isTerm := rfl))
    elabCommand (← `(command| theorem $varsName : ∀ i, i ∈ ($rule).head.variables := by decide))
    elabCommand (← `(command| theorem $bundle {m} (w : Fin m) (env : Fin $arity → Fin m) :
      LogicalStaticQueryList.listBundle ($rule).queries w env = LogicalStaticQueries.bundle $n $isTerm w env :=
      LogicalStaticQueryList.original_bundle $n $isTerm w env))

derive_static_query_certificates

end PPAC.Migration.Internal.LogicalStaticPatterns
