import PPAC.Migration.Internal.FreeWeakenValueSyntax

/-! 所有内部自然索引的实际后继变量值存在、唯一、自然及精确域。 -/
namespace PPAC.Migration.Internal.FreeWeakenValue
open Source SourceAlgebra SourceLogic OmegaSyntax FreeWeakenValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w idx y : Fin m)
    (hw : Derives Γ (omega w)) (hv : Derives Γ (shifted w idx y)) : Derives Γ (.mem y w) := by
  obtain_object B := (successor (Fin.last m) idx.castSucc).conj (SyntaxVariableSyntax.code false w.castSucc (Fin.last m) y.castSucc)
    from hv in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw B)
  exact HornVariableValue.code_natural (ZFContext.under hZ B) false _ _ _ hw1 (.conjR (.hyp (Or.inl rfl)))

theorem at_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w idx y s : Fin m)
    (hs : Derives Γ (successor s idx)) :
    Derives Γ ((shifted w idx y).iff (SyntaxVariableSyntax.code false w s y)) := by
  apply Derives.conjI
  · apply Derives.impI
    let E := shifted w idx y
    let B := (successor (Fin.last m) idx.castSucc).conj (SyntaxVariableSyntax.code false w.castSucc (Fin.last m) y.castSucc)
    let Δ := Context.add B (Context.image Formula.raise (Context.add E Γ))
    apply Derives.exE (p := B) (.hyp (Or.inl rfl))
    have hs1 : Derives Δ (successor s.castSucc idx.castSucc) := of_eq (successor_rename s idx Fin.castSucc) (under (add hs E) B)
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have heq := InsertLogic.unique _ _ _ _ (ZFContext.arithmetic (ZFContext.under (ZFContext.add hZ E) B)).base.extensionality (.conjL hB) hs1
    have ho := code_index_subst _ _ _ _ heq (.conjR hB)
    exact of_eq (SyntaxVariableSyntax.code_rename false w s y Fin.castSucc).symm ho
  · apply Derives.impI
    exact intro_shifted w idx y s (add hs _) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.FreeWeakenValue
