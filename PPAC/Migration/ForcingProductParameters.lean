/- Source CohenForcing.Condition uses countable graphs with values in Bool.
Instantiate the accepted carrier/action construction at internal omega and
von Neumann two, directly consuming native omega/one/successor constructors. -/
import PPAC.Migration.ForcingProductFamily
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Ord.Arithmetic.Semantics

namespace PPAC.Migration.ForcingProductParameters
ppac_model M in_universe u
set_option maxRecDepth 8192

/-- Existing ordinal-one and successor predicates define exactly von Neumann two. -/
def two {m : Nat} (B : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (Project.Formula.isOrdinalOne (.bound 0))
    (Project.Formula.isSuccessor (.bound B.succ) (.bound 0)))

theorem two_freeClosed {m : Nat} (B : Fin m) : (two B).FreeClosed := by
  simp -implicitDefEqProofs [two, Definitional.Formula.FreeClosed]

theorem two_semantics {m : Nat} (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m) (B : Fin m) :
    Project.Formula.satisfies env (two B) ↔ ∃ one, (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one ∧
      (Project.FirstOrderSemantics.reduct M).SuccessorOf (env.bound B) one := by
  simp only [two, Project.Formula.satisfies_exists_iff, Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_isOrdinalOne_iff, Project.Formula.satisfies_isSuccessor_iff,
    Project.Term.eval_bound]
  rfl

end PPAC.Migration.ForcingProductParameters
