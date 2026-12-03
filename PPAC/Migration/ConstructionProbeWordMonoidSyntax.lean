/- Pure membership certificate for the actual source Word left-cancel monoid. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeWordMonoid

namespace PPAC.Migration.ConstructionProbeWordMonoidSyntax
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeWordMonoid
open ForcingDiagramOrder (Product product product_semantics)
set_option maxRecDepth 8192

def multiplicationGraph {m : Nat} (w D S zero mul A b W E G : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.forallE (.iff (ProjectSyntax.encode id (product G.succ.succ.succ 2 1 0))
    (.conj (.mem (.bound 2) (.bound W.succ.succ.succ))
      (ConstructionProbeEvaluationSyntax.eval w.succ.succ.succ D.succ.succ.succ S.succ.succ.succ zero.succ.succ.succ mul.succ.succ.succ A.succ.succ.succ b.succ.succ.succ W.succ.succ.succ E.succ.succ.succ 2 1 0)))))

interpret_project_formula multiplicationGraph {m} (w D S zero mul A b W E G) ↔ MultiplicationGraph hM
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeEvaluationSyntax.eval_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), product_semantics (M := M),
    ConstructionProbeEvaluationSyntax.eval_semantics hM]

end PPAC.Migration.ConstructionProbeWordMonoidSyntax
