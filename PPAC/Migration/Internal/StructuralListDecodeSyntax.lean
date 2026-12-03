import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListTracePrefix

/-! 有效列表的精确一步分解；尾码有效性仍为实际内部有限轨迹。 -/
namespace PPAC.Migration.Internal.StructuralListDecodeSyntax
open Source SourceAlgebra SourceLogic StructuralListSyntax StructuralListTraceSyntax

source_relation tailCase {m k} (w n : Fin m) via r := ⟪∃ x, valid(w, x) ∧ step(w, x, n)⟫
source_relation decomposition {m k} (w n : Fin m) via r := ⟪nilCode(w, n) ∨ tailCase(w, n)⟫

theorem intro_tail {m} {Γ : Context m} (w n t : Fin m) (ht : Derives Γ (valid w t)) (hs : Derives Γ (step w t n)) : Derives Γ (tailCase w n) := by
  apply Derives.exI t
  simp only [Formula.instantiate, Formula.rename, valid_rename, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI ht hs
end PPAC.Migration.Internal.StructuralListDecodeSyntax
