import PPAC.Migration.Internal.SyntaxMixedFormulaStateSyntax

/-! 混合环境和目标公式的实际唯一自然状态码；仅七字段cell复用原编码。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaState
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxForestSyntax SyntaxMixedFormulaStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem legal_inputs {m} {Γ : Context m} (w r s a b c d q : Fin m) (hl : Derives Γ (legal w r s a b c d q)) :
    Derives Γ (inputs 7 w (seven r s a b c d q)) := by
  have hR := Derives.conjL (.conjL hl)
  have hS := Derives.conjR (.conjL hl)
  have hr := Derives.conjL (.conjL (.conjR (.conjR hR)))
  have hs := Derives.conjL (.conjL (.conjR (.conjR hS)))
  have ha := Derives.conjL hR
  have hb := Derives.conjL hS
  have hcd := Derives.conjL (.conjR hR)
  have hq := Derives.conjL (FormulaCodeProperties.guards w q c d (.conjR hl))
  apply intro_inputs
  intro j
  have hj : j = (0 : Fin 7) ∨ j = (1 : Fin 7) ∨ j = (2 : Fin 7) ∨ j = (3 : Fin 7) ∨ j = (4 : Fin 7) ∨ j = (5 : Fin 7) ∨ j = (6 : Fin 7) := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr
  · exact hs
  · exact ha
  · exact hb
  · exact .conjL hcd
  · exact .conjR hcd
  · exact hq

use_formula_proofs State.natural []
end PPAC.Migration.Internal.SyntaxMixedFormulaState
