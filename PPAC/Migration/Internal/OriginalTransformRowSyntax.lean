import PPAC.Migration.Internal.OriginalTermProgramBridge
import PPAC.Migration.Internal.OriginalArgumentsTraceRules

/-! 原项／参数／公式的五字段数值行接口；kind为固定语法索引，其余值均内部。 -/
namespace PPAC.Migration.Internal.OriginalTransformRowSyntax
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

source_relation row {m k} (kind : Nat) (w mode depth parameter input output r : Fin m) via ρ :=
  SyntaxNodeSyntax.constructor 5 kind w (HornRowFields.five mode depth parameter input output) r
  naturality_by simp only [row, SyntaxNodeSyntax.constructor_rename, FreeWeakenResultSyntax.five_map]

source_relation run {m k} (kind : Nat) (w mode depth parameter input output : Fin m) via ρ :=
  ⟪∃ x, (row(kind, w, mode, depth, parameter, input, output, x) ∧ HornLookupConditionSyntax.condition(w, x))⟫

theorem intro_run {m} {Γ : Context m} (kind : Nat) (w mode depth parameter input output r : Fin m)
    (hr : Derives Γ (row kind w mode depth parameter input output r))
    (ht : Derives Γ (HornLookupConditionSyntax.condition w r)) : Derives Γ (run kind w mode depth parameter input output) := by
  apply Derives.exI r
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, row_rename, HornLookupConditionSyntax.condition_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr ht)

end PPAC.Migration.Internal.OriginalTransformRowSyntax
