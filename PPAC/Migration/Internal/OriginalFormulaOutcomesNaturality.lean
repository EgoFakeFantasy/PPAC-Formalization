import PPAC.Migration.Internal.OriginalFormulaTraceEquation

/-! 十一数值分支的输入／输出自然性；无需预给根行或组件自然性。 -/
namespace PPAC.Migration.Internal.OriginalFormulaOutcomesNaturality
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax OriginalFormulaCaseSyntax OriginalFormulaTraceEquation
open SyntaxRenameQuerySyntax (of_eq)

theorem constant_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat)
    (w n q : Fin m) (hw : Derives Γ (omega w)) (he : Derives Γ (OriginalFormulaLocalData.constant tag w n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) :=
  .conjI (SyntaxNodeInjective.constructor_range hZ 0 tag w Fin.elim0 n hw (.conjL he))
    (SyntaxNodeInjective.constructor_range hZ 0 tag w Fin.elim0 q hw (.conjR he))

theorem binary_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag kind : Nat)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (binaryCase tag kind w mode depth parameter n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) := by
  with_zf hZ as hZ1 : obtain_objects 4, B := binaryBody tag kind w mode depth parameter n q from he in Δ : Γ
  have hw1 : Derives Δ (omega (old 4 w)) := of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact .conjI (SyntaxNodeInjective.constructor_range hZ1 2 tag (old 4 w) (SyntaxAtomSyntax.two (slot 4 0) (slot 4 1)) (old 4 n) hw1 (.conjL (.conjL hB)))
    (SyntaxNodeInjective.constructor_range hZ1 2 tag (old 4 w) (SyntaxAtomSyntax.two (slot 4 2) (slot 4 3)) (old 4 q) hw1 (.conjR (.conjL hB)))

theorem unary_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (unaryCase tag w mode depth parameter n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) := by
  with_zf hZ as hZ1 : obtain_objects 2, B := unaryBody tag w mode depth parameter n q from he in Δ : Γ
  have hw1 : Derives Δ (omega (old 2 w)) := of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact .conjI (SyntaxNodeInjective.constructor_range hZ1 1 tag (old 2 w) (fun _ => slot 2 0) (old 2 n) hw1 (.conjL (.conjL hB)))
    (SyntaxNodeInjective.constructor_range hZ1 1 tag (old 2 w) (fun _ => slot 2 1) (old 2 q) hw1 (.conjR (.conjL hB)))

theorem application_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (applicationCase w mode depth parameter n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) := by
  with_zf hZ as hZ1 : obtain_objects 3, B := applicationBody w mode depth parameter n q from he in Δ : Γ
  have hw1 : Derives Δ (omega (old 3 w)) := of_eq (omega_rename w (old 3)) (HornBinderRules.under_body 3 hw B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact .conjI (OriginalFormulaApplicationNaturality.output_natural hZ1 _ _ _ _ hw1 (.conjL (.conjL hB)))
    (OriginalFormulaApplicationNaturality.output_natural hZ1 _ _ _ _ hw1 (.conjR (.conjL hB)))

theorem binder_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (binderCase tag w mode depth parameter n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) := by
  obtain_object B := binderBody tag w mode depth parameter n q from he in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw B)
  exact unary_natural (ZFContext.under hZ B) tag w.castSucc mode.castSucc (Fin.last m) parameter.castSucc n.castSucc q.castSucc hw1 (.conjR (.hyp (Or.inl rfl)))

theorem outcomes_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (outcomes w mode depth parameter n q)) :
    Derives Γ ((Formula.mem n w).conj (.mem q w)) := by
  apply OriginalFormulaTraceEquation.eliminate_outcomes w mode depth parameter n q _ he
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact constant_natural (ZFContext.add hZ _) 0 w n q (add hw _) (.hyp (Or.inl rfl))
  · exact constant_natural (ZFContext.add hZ _) 1 w n q (add hw _) (.hyp (Or.inl rfl))
  · exact application_natural (ZFContext.add hZ _) w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binary_natural (ZFContext.add hZ _) 3 1 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact unary_natural (ZFContext.add hZ _) 4 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binary_natural (ZFContext.add hZ _) 5 3 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binary_natural (ZFContext.add hZ _) 6 3 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binary_natural (ZFContext.add hZ _) 7 3 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binary_natural (ZFContext.add hZ _) 8 3 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binder_natural (ZFContext.add hZ _) 9 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))
  · exact binder_natural (ZFContext.add hZ _) 10 w mode depth parameter n q (add hw _) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.OriginalFormulaOutcomesNaturality
