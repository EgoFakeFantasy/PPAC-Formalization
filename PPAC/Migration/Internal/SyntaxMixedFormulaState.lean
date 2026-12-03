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

theorem natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d q h : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (cell w r s a b c d q h)) : Derives Γ (.mem h w) :=
  SyntaxForests.range hZ 7 w (seven r s a b c d q) h hw hc

theorem same_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h r s a b c d q r1 s1 a1 b1 c1 d1 q1 : Fin m) (j : Fin 7)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (cell w r s a b c d q h))
    (hd : Derives Γ (cell w r1 s1 a1 b1 c1 d1 q1 h)) :
    Derives Γ (.equal (seven r s a b c d q j) (seven r1 s1 a1 b1 c1 d1 q1 j)) :=
  SyntaxForestInjective.input_eq hZ 7 w _ _ h j hw hc hd

theorem same_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h r s a b c d q r1 s1 a1 b1 c1 d1 q1 : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (cell w r s a b c d q h))
    (hd : Derives Γ (cell w r1 s1 a1 b1 c1 d1 q1 h)) :
    Derives Γ (equalParams r s a b c d q r1 s1 a1 b1 c1 d1 q1) := by
  have he (j : Fin 7) := same_field hZ w h r s a b c d q r1 s1 a1 b1 c1 d1 q1 j hw hc hd
  exact .conjI (he 0) (.conjI (he 1) (.conjI (he 2) (.conjI (he 3) (.conjI (he 4) (.conjI (he 5) (he 6))))))
end PPAC.Migration.Internal.SyntaxMixedFormulaState
