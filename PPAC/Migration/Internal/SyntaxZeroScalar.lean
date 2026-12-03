import PPAC.Migration.Internal.SyntaxAtomLogic

/-! membership的唯一关系编号0是原leaf(0)树码，恰为实际内部数码2；不混同编号和树码。 -/
namespace PPAC.Migration.Internal.SyntaxZeroScalar
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxNumeralSyntax SyntaxAtomSyntax SyntaxAtomLogic
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w s : Fin m) (hw : Derives Γ (omega w))
    (hs : Derives Γ (zeroScalar w s)) : Derives Γ (.mem s w) := SyntaxNodeInjective.constructor_range hZ 0 0 w Fin.elim0 s hw hs

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w s t : Fin m) (hw : Derives Γ (omega w))
    (hs : Derives Γ (zeroScalar w s)) (ht : Derives Γ (zeroScalar w t)) : Derives Γ (.equal s t) :=
  SyntaxConstructors.unique hZ 0 0 w Fin.elim0 s t hw hs ht

theorem index_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w i s : Fin m) (hw : Derives Γ (omega w))
    (hs : Derives Γ (scalar w i s)) : Derives Γ ((zeroScalar w s).iff (numeral 0 i)) := by
  apply Derives.conjI
  · assume_object Z : zeroScalar w s in_context Ξ := Γ
    let C := constructorBody 0 0 w Fin.elim0 s
    let Δ := Context.add C (Context.image Formula.raise Ξ)
    apply eliminate_constructor 0 0 w Fin.elim0 s _ (.hyp (Or.inl rfl))
    have hZ1 : ZFContext.Evidence Δ := ZFContext.under (ZFContext.add hZ Z) C
    have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under (add hw Z) C
    have hs1 : Derives Δ (scalar w.castSucc i.castSucc s.castSucc) := by simpa only [Formula.raise, scalar_rename] using under (add hs Z) C
    have hC : Derives Δ C := .hyp (Or.inl rfl)
    have heq := SyntaxNodes.tags_equal hZ1 0 0 _ _ _ Fin.elim0 Fin.elim0 _ hw1 hs1 (.conjR hC)
    have hout := SyntaxNumeralSyntax.output_subst 0 _ _ (eq_symm heq) (.conjL hC)
    simpa only [Formula.raise, numeral_rename] using hout
  · apply Derives.impI
    exact intro_constructor 0 0 w Fin.elim0 s i (.hyp (Or.inl rfl)) (add hs _)
end PPAC.Migration.Internal.SyntaxZeroScalar
