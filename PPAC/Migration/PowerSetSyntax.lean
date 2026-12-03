import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ObjectTransfiniteRecursion

/-! 原PowerSet的纯成员/等词展开；没有新增函数符号。 -/
namespace PPAC.Migration.PowerSetSyntax
open Source SourceAlgebra SourceLogic RestrictionSyntax

source_relation powerOf {m k} (w v : Fin m) via r := ⟪∀ u, u ∈ w ↔ subset(u, v)⟫

source_relation powerExists {m k} (v : Fin m) via r := ⟪∃ x, powerOf(x, v)⟫

theorem power_core : Source.SetLanguage.powerSet = (powerExists (0 : Fin 1)).close := rfl

theorem power_instance {m} {Γ : Context m} (v : Fin m)
    (hp : Derives Γ (Source.SetLanguage.powerSet.rename Fin.elim0)) : Derives Γ (powerExists v) := by
  rw [power_core] at hp
  have hi := specialize_close (powerExists (0 : Fin 1)) (fun _ => v) hp
  simpa only [powerExists_rename] using hi

theorem power_at {m} {Γ : Context m} (w v z : Fin m) (hp : Derives Γ (powerOf w v)) :
    Derives Γ ((Formula.mem z w).iff (subset z v)) := by
  have hi := Derives.allE z hp
  simpa only [Formula.instantiate, Formula.rename, subset_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.PowerSetSyntax
