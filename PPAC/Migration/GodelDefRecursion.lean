/- Internal zero/successor/limit recursion for the pinned original Godel Def
output formula. Consumes the existing native three-branch recursion theorem;
no new recursion kernel, external ordinal recursion or Choice axiom. -/
import PPAC.Migration.GodelDefOutput
import PPAC.Migration.ProjectSyntax
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

namespace PPAC.Migration.GodelDefRecursion
ppac_model M in_universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Bridge the already existing encoders; both satisfaction relations are reused. -/
theorem encode_semantics {N : SetTheory.Structure.{u}} (hExt : SetTheory.Extensional N)
    {n m : Nat} (p : Source.Formula n) (r : Fin n → Fin m) (env : SetTheory.Env N m) :
    Project.Formula.satisfies env (ProjectSyntax.encode r p) ↔
      Source.Formula.Realize N.mem (fun i => env.bound (r i)) p := by
  induction p generalizing m with
  | bot => simp only [ProjectSyntax.encode, Project.Formula.satisfies_falsum_iff, Source.Formula.Realize]
  | mem => simp only [ProjectSyntax.encode, Project.Formula.satisfies_mem_iff, Project.Term.eval_bound, Source.Formula.Realize]
  | equal => exact Project.Formula.satisfies_extensionalEq_iff_eq hExt _ _ _
  | imp p q hp hq =>
      simp only [ProjectSyntax.encode, Project.Formula.satisfies_imp_iff,
        Source.Formula.Realize, hp, hq]
  | conj p q hp hq =>
      simp only [ProjectSyntax.encode, Project.Formula.satisfies_conj_iff,
        Source.Formula.Realize, hp, hq]
  | disj p q hp hq =>
      simp only [ProjectSyntax.encode, Project.Formula.satisfies_disj_iff,
        Source.Formula.Realize, hp, hq]
  | all p hp =>
      simp only [ProjectSyntax.encode, Project.Formula.satisfies_forall_iff, Source.Formula.Realize]
      apply forall_congr'
      intro x
      have he : (fun i => (env.push x).bound (ProjectSyntax.lift r i)) =
          Fin.lastCases x (fun i => env.bound (r i)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;>
          simp only [ProjectSyntax.lift, SetTheory.Env.push, Fin.lastCases_last,
            Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]
      simpa only [he] using hp (ProjectSyntax.lift r) (env.push x)
  | ex p hp =>
      simp only [ProjectSyntax.encode, Project.Formula.satisfies_exists_iff, Source.Formula.Realize]
      apply exists_congr
      intro x
      have he : (fun i => (env.push x).bound (ProjectSyntax.lift r i)) =
          Fin.lastCases x (fun i => env.bound (r i)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;>
          simp only [ProjectSyntax.lift, SetTheory.Env.push, Fin.lastCases_last,
            Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]
      simpa only [he] using hp (ProjectSyntax.lift r) (env.push x)

end PPAC.Migration.GodelDefRecursion
