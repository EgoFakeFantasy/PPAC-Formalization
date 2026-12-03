import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphLogic

/-! 对象并集与单元素插入公式；Source.successor保持原编码。 -/
namespace PPAC.Migration.InsertSyntax
open Source SourceAlgebra PairSyntax

source_relation unionFiber {m k} (a z : Fin m) via r := ⟪∃ x, x ∈ a ∧ z ∈ x⟫

source_relation unionOf {m k} (u a : Fin m) via r := ⟪∀ u1, u1 ∈ u ↔ unionFiber(a, u1)⟫

source_relation unionExists {m k} (a : Fin m) via r := ⟪∃ x, unionOf(x, a)⟫

source_relation insert {m k} (b a x : Fin m) via r := ⟪∀ u, u ∈ b ↔ u ∈ a ∨ u = x⟫

source_relation insertExists {m k} (a x : Fin m) via r := ⟪∃ x1, insert(x1, a, x)⟫

theorem union_core : Source.SetLanguage.union = (unionExists (0 : Fin 1)).close := rfl

theorem union_instance {m} {Γ : Context m} (a : Fin m)
    (h : Derives Γ (Source.SetLanguage.union.rename Fin.elim0)) : Derives Γ (unionExists a) := by
  rw [union_core] at h
  have hi := specialize_close (unionExists (0 : Fin 1)) (fun _ => a) h
  simpa only [unionExists_rename] using hi

theorem union_at {m} {Γ : Context m} (u a z : Fin m) (h : Derives Γ (unionOf u a)) :
    Derives Γ ((Formula.mem z u).iff (unionFiber a z)) := by
  have hi := Derives.allE z h
  simpa only [Formula.instantiate, Formula.rename, unionFiber_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem insert_at {m} {Γ : Context m} (b a x z : Fin m) (h : Derives Γ (insert b a x)) :
    Derives Γ ((Formula.mem z b).iff ((Formula.mem z a).disj (.equal z x))) := by
  have hi := Derives.allE z h
  simpa only [Formula.instantiate, Formula.rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.InsertSyntax
