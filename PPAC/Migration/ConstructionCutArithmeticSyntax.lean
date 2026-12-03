/- Native pure-set certificate for actual general cut addition and maximum,
consumed by the fixed ProbeMargins interval formulas. -/
import PPAC.Migration.ConstructionCutArithmetic

namespace PPAC.Migration.ConstructionCutArithmeticSyntax
ppac_model M in_universe u
open ConstructionCutArithmetic
set_option maxRecDepth 8192

def maxCut {m : Nat} (a b c : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound (0 : Fin (m+1))) (.bound c.succ)) (.disj (.mem (.bound (0 : Fin (m+1)))
  (.bound a.succ)) (.mem (.bound (0 : Fin (m+1))) (.bound b.succ)))))

theorem maxCut_freeClosed {m : Nat} (a b c : Fin m) : (maxCut a b c).FreeClosed := by
  simp -implicitDefEqProofs [maxCut,Definitional.Formula.FreeClosed]

theorem maxCut_semantics {m : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m) (a b c : Fin m) :
    Project.Formula.satisfies env (maxCut a b c) ↔
      MaxCut (env.bound a) (env.bound b) (env.bound c) := by
  simp only
  [maxCut,MaxCut,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_disj_iff]
  rfl

end PPAC.Migration.ConstructionCutArithmeticSyntax
