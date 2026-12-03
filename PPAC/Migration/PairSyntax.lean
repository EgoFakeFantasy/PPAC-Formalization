import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.DeriveRenaming
import PPAC.Migration.SourceLogic
import PPAC.Migration.SourceStatements

/-! 与锁定源定义逐式相同的Kuratowski对语法，变量与见证都在对象语言内。 -/
namespace PPAC.Migration.PairSyntax
open Source SourceAlgebra

source_relation pair {m k} (p x y : Fin m) via r := ⟪∀ u, u ∈ p ↔ u = x ∨ u = y⟫

source_relation pairExists {m k} (x y : Fin m) via r := ⟪∃ x1, pair(x1, x, y)⟫

source_relation ordered {m k} (p x y : Fin m) via r :=
  ⟪∃ x1 x2, pair(x1, x, x) ∧ pair(x2, x, y) ∧ pair(p, x1, x2)⟫

source_relation orderedExists {m k} (x y : Fin m) via r := ⟪∃ x1, ordered(x1, x, y)⟫

source_relation sameMembers {m k} (p q : Fin m) via r := ⟪∀ u, u ∈ p ↔ u ∈ q⟫

theorem ordered_original {m} (p x y : Fin m) : Source.SetLanguage.orderedPair p x y = ordered p x y := rfl

theorem pairing_core : Source.SetLanguage.pairing = (pairExists (0 : Fin 2) 1).close := rfl

theorem extensionality_core : Source.SetLanguage.extensionality =
    ((sameMembers (0 : Fin 2) 1).imp (.equal 0 1)).close := rfl

theorem args2_first {α : Type u} (x y : α) : Source.SetLanguage.args2 x y 0 = x := rfl

theorem args2_second {α : Type u} (x y : α) : Source.SetLanguage.args2 x y 1 = y := by
  change Fin.cases x (Source.SetLanguage.args1 y) (Fin.succ (0 : Fin 1)) = y
  rw [Fin.cases_succ]
  rfl

theorem pairing_instance {m} {Γ : Context m} (x y : Fin m)
    (h : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0)) : Derives Γ (pairExists x y) := by
  rw [pairing_core] at h
  have hi := specialize_close (pairExists (0 : Fin 2) 1) (Source.SetLanguage.args2 x y) h
  simpa only [pairExists_rename, args2_first, args2_second] using hi

theorem extensionality_instance {m} {Γ : Context m} (p q : Fin m)
    (h : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0)) :
    Derives Γ ((sameMembers p q).imp (.equal p q)) := by
  rw [extensionality_core] at h
  have hi := specialize_close ((sameMembers (0 : Fin 2) 1).imp (.equal 0 1)) (Source.SetLanguage.args2 p q) h
  simpa only [Formula.rename, sameMembers_rename, args2_first, args2_second] using hi
end PPAC.Migration.PairSyntax
