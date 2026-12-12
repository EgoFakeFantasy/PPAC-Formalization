import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.HornVariableValue

/-! 自由变量后继值的纯对象图；后继和变量码均由实际内部见证表示。 -/
namespace PPAC.Migration.Internal.FreeWeakenValueSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation shifted {m k} (w idx y : Fin m) via ρ :=
  ⟪∃ x, successor(x, idx) ∧ SyntaxVariableSyntax.code(false, w, x, y)⟫

theorem intro_shifted {m} {Γ : Context m} (w idx y s : Fin m) (hs : Derives Γ (successor s idx))
    (hc : Derives Γ (SyntaxVariableSyntax.code false w s y)) : Derives Γ (shifted w idx y) := by
  apply Derives.exI s
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, successor_rename, SyntaxVariableSyntax.code_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hs hc)

object_subst_rule successor_input_subst for successor () [s i] along i => j using he hs

theorem code_index_subst {m} {Γ : Context m} (w i j y : Fin m) (he : Derives Γ (.equal i j))
    (hc : Derives Γ (SyntaxVariableSyntax.code false w i y)) : Derives Γ (SyntaxVariableSyntax.code false w j y) := by
  subst_object he in hc at_matrix
    (SyntaxVariableSyntax.code false w.castSucc (Fin.last m) y.castSucc) via [SyntaxVariableSyntax.code_rename]

end PPAC.Migration.Internal.FreeWeakenValueSyntax
