import PPAC.Migration.Internal.SyntaxRenameStateSyntax

/-! 七个内部自然字段的实际唯一状态码及全部反向字段恢复。 -/
namespace PPAC.Migration.Internal.SyntaxRenameState
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxForestSyntax SyntaxRenameStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem legal_inputs {m} {Γ : Context m} (w r s a b c d q : Fin m) (hl : Derives Γ (legal w r s a b c d q)) :
    Derives Γ (inputs 7 w (seven r s a b c d q)) := by
  have hr := SyntaxMapCodeDecode.natural w a c r (.conjL hl)
  have hs := SyntaxMapCodeDecode.natural w b d s (.conjL (.conjR hl))
  have hc := SyntaxMapCodeDecode.contexts w a c r (.conjL hl)
  have hd := SyntaxMapCodeDecode.contexts w b d s (.conjL (.conjR hl))
  have hq := Derives.conjL (FormulaCodeProperties.guards w q c d (.conjR (.conjR hl)))
  apply intro_inputs
  intro j
  have hj : j = (0 : Fin 7) ∨ j = (1 : Fin 7) ∨ j = (2 : Fin 7) ∨ j = (3 : Fin 7) ∨ j = (4 : Fin 7) ∨ j = (5 : Fin 7) ∨ j = (6 : Fin 7) := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr
  · exact hs
  · exact .conjL hc
  · exact .conjL hd
  · exact .conjR hc
  · exact .conjR hd
  · exact hq

formula_proofs State.natural {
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
}
end PPAC.Migration.Internal.SyntaxRenameState
