import PPAC.Migration.SourceSyntax

/-! Evaluation of the last-slot assignment at a concrete source coordinate.
Both equations are the ordinary Fin.lastCases branch equations. -/
namespace PPAC.Migration.MatrixCoordinates

theorem earlier {n : Nat} {α : Sort u} (last : α) (values : Fin n → α)
    (i : Fin (n+1)) (lt : i.val < n) :
    Fin.lastCases (motive := fun _ => α) last values i = values ⟨i.val, lt⟩ := by
  exact Fin.lastCases_castSucc (⟨i.val, lt⟩ : Fin n)

theorem finalSlot {n : Nat} {α : Sort u} (last : α) (values : Fin n → α)
    (i : Fin (n+1)) (eq : i.val = n) :
    Fin.lastCases (motive := fun _ => α) last values i = last := by
  have same : i = Fin.last n := Fin.ext eq
  subst i
  exact Fin.lastCases_last

end PPAC.Migration.MatrixCoordinates
