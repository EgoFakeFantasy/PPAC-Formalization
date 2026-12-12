import PPAC.Migration.Internal.PureSyntaxRules
import PPAC.Migration.Internal.OriginalHeadDisjoint

/-! 纯语法原Horn行及任意内部轨迹条件；定义不引用Term／TermList／FormulaCode类型结论。 -/
namespace PPAC.Migration.Internal.PureSyntaxTrace
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax

def four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

theorem four_map {α β : Type} (a b c d : α) (f : α → β) : (fun i => f (four a b c d i)) = four (f a) (f b) (f c) (f d) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun z => Fin.elim0 z) l) k) j) i

source_relation termRow {m l} (w b f n r : Fin m) via ρ := SyntaxNodeSyntax.constructor 3 0 w (SyntaxAtomSyntax.three b f n) r
  naturality_by simp only [termRow, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

source_relation argumentRow {m l} (w b f k n r : Fin m) via ρ := SyntaxNodeSyntax.constructor 4 1 w (four b f k n) r
  naturality_by simp only [argumentRow, SyntaxNodeSyntax.constructor_rename, four_map]

source_relation formulaRow {m l} (w b f n r : Fin m) via ρ := SyntaxNodeSyntax.constructor 3 4 w (SyntaxAtomSyntax.three b f n) r
  naturality_by simp only [formulaRow, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

source_relation closed {m l} (w R : Fin m) via ρ := .all
  ((Formula.mem (Fin.last m) R.castSucc).imp (HornStepSyntax.step PureSyntaxRules.rules w.castSucc (Fin.last m) R.castSucc))
  naturality_by simp only [closed, Formula.rename, HornStepSyntax.step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation witness {m l} (w r R : Fin m) via ρ :=
  ⟪RestrictionSyntax.subset(R, w) ∧ (r ∈ R ∧ closed(w, R))⟫

source_relation condition {m l} (w r : Fin m) via ρ := ⟪∃ x, witness(w, r, x)⟫

source_relation term {m l} (w b f n : Fin m) via ρ := ⟪∃ x, (termRow(w, b, f, n, x) ∧ condition(w, x))⟫

source_relation arguments {m l} (w b f k n : Fin m) via ρ :=
  ⟪∃ x, (argumentRow(w, b, f, k, n, x) ∧ condition(w, x))⟫

source_relation formula {m l} (w b f n : Fin m) via ρ :=
  ⟪∃ x, (formulaRow(w, b, f, n, x) ∧ condition(w, x))⟫

theorem closed_at {m} {Γ : Context m} (w R r : Fin m) (hc : Derives Γ (closed w R)) (hr : Derives Γ (.mem r R)) :
    Derives Γ (HornStepSyntax.step PureSyntaxRules.rules w r R) := by
  have ht : Derives Γ ((Formula.mem r R).imp (HornStepSyntax.step PureSyntaxRules.rules w r R)) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, HornStepSyntax.step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE r hc)
  exact .impE ht hr

theorem intro_condition {m} {Γ : Context m} (w r R : Fin m) (hw : Derives Γ (witness w r R)) : Derives Γ (condition w r) := by
  apply Derives.exI R
  exact of_eq (by simp only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hw

theorem intro_term {m} {Γ : Context m} (w b f n r : Fin m)
    (hr : Derives Γ (termRow w b f n r)) (hc : Derives Γ (condition w r)) : Derives Γ (term w b f n) := by
  apply Derives.exI r
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, termRow_rename, condition_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr hc)

end PPAC.Migration.Internal.PureSyntaxTrace
