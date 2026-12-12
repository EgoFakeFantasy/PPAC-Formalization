import YesMetaZFC.Model.SetTheory.OrderSemantics
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy
import YesMetaZFC.SetTheory.Separation

namespace PPAC.Migration.ExactSeparation
open YesMetaZFC SetTheory Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {n : Nat} {Q : M.Domain → Prop}
variable (hZF : M.Models ZF) (schema : UnarySchema n) (env : Env M n) (carrier : M.Domain)
include hZF

/-- Separate a definable predicate inside the specified internal carrier. -/
theorem restrict (read : ∀ x, schema.denote env x ↔ Q x) :
    ∃ A, ∀ x, M.mem x A ↔ M.mem x carrier ∧ Q x := by
  obtain ⟨A, hA⟩ := ZF.separation_exists_d hZF schema env carrier
  exact ⟨A, fun x => (hA x).trans (and_congr Iff.rfl (read x))⟩

/-- A bound for every witness makes separation exact and supplies the subset proof. -/
theorem bounded_subset (read : ∀ x, schema.denote env x ↔ Q x)
    (bound : ∀ x, Q x → M.mem x carrier) :
    ∃ A, (∀ x, M.mem x A ↔ Q x) ∧ M.MemberSubset A carrier := by
  obtain ⟨A,hA⟩ := restrict hZF schema env carrier read
  exact ⟨A,fun x => (hA x).trans ⟨And.right,fun h => ⟨bound x h,h⟩⟩,
    fun x hx => ((hA x).mp hx).1⟩

theorem bounded (read : ∀ x, schema.denote env x ↔ Q x)
    (bound : ∀ x, Q x → M.mem x carrier) : ∃ A, ∀ x, M.mem x A ↔ Q x := by
  obtain ⟨A,hA,_⟩ := bounded_subset hZF schema env carrier read bound
  exact ⟨A,hA⟩

end PPAC.Migration.ExactSeparation
