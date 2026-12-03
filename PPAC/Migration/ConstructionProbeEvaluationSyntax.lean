/- Object-language history, evaluation and exact pinned Raw.eval equations.
The native recursive-sequence schema is reused without adding a proof kernel. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeEvaluation

namespace PPAC.Migration.ConstructionProbeEvaluationSyntax
ppac_model M in_universe u
open ConstructionProbeEvaluation ConstructionProbeRaw
set_option maxRecDepth 8192

def history {m : Nat} (w D S zero mul A b W E f x input H n : Fin m) : Project.Formula 1 m :=
  Project.Formula.isRecursiveSequenceIn PureKuratowskiProject.convention
    (stepSchema w D S zero mul A b W E f x input)
    (Definitional.TermVector.boundParameters m 0) (.bound H) (.bound n) (.bound W)

model_formula_contract history {m} (w D S zero mul A b W E f x input H n) ↔ History hM
  closed_by by
    apply Project.Formula.isRecursiveSequenceIn_freeClosed
    all_goals simp
  semantics_by by
    rw [history,Project.Formula.satisfies_isRecursiveSequenceIn_iff
      (KuratowskiZF.interpretation hM) (ModelTransfer.project_models_iff.mp hM).1,
      Definitional.TermVector.evalEnv_boundParameters_zero]
    have he : (stepSchema w D S zero mul A b W E f x input).denote env =
        Step (env.bound w) (env.bound D) (env.bound S) (env.bound zero) (env.bound mul)
          (env.bound A) (env.bound b) (env.bound W) (env.bound E) (env.bound f) (env.bound x) (env.bound input) := by
      funext H y
      exact propext (stepSchema_semantics hM env w D S zero mul A b W E f x input H y)
    rw [he]
    rfl

def eval {m : Nat} (w D S zero mul A b W E q input y : Fin m) : Project.Formula 1 m :=
  (.conj (.mem (.bound input) (.bound W)) (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
    (.mem (.bound 4) (.bound w.succ.succ.succ.succ.succ)) (.conj (.mem (.bound 3) (.bound
    w.succ.succ.succ.succ.succ)) (.conj (Project.Formula.isSuccessor (.bound 3) (.bound 4)) (.conj
    (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 2 4 S.succ.succ.succ.succ.succ)) (.conj
    (.mem (.bound 1) (.bound D.succ.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id
    (PairSyntax.ordered q.succ.succ.succ.succ.succ 2 1)) (.conj (history w.succ.succ.succ.succ.succ
    D.succ.succ.succ.succ.succ S.succ.succ.succ.succ.succ zero.succ.succ.succ.succ.succ
    mul.succ.succ.succ.succ.succ A.succ.succ.succ.succ.succ b.succ.succ.succ.succ.succ
    W.succ.succ.succ.succ.succ E.succ.succ.succ.succ.succ 2 1 input.succ.succ.succ.succ.succ 0 3)
    (ProjectSyntax.encode id (Source.SetLanguage.edge 0 4 y.succ.succ.succ.succ.succ)))))))))))))))

interpret_project_formula eval {m} (w D S zero mul A b W E q input y) ↔ Eval hM
  closed_with [ProjectSyntax.freeClosed, history_freeClosed, Project.Formula.isSuccessor,
    Project.Formula.extensionalEq_freeClosed_iff]
  interpreted_with [Project.Formula.satisfies_isSuccessor_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), ForcingSupportSize.mapsTo_semantics (M := M),
    KuratowskiZF.source_code, KuratowskiZF.source_edge, history_semantics hM]

end PPAC.Migration.ConstructionProbeEvaluationSyntax
