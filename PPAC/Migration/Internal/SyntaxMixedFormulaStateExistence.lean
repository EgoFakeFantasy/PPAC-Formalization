import PPAC.Migration.Internal.SyntaxMixedFormulaState

/-! 混合合法元数据实际取得自然状态见证；不使用仅IndexMap的旧legal。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaStateExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxForestSyntax SyntaxMixedFormulaStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem actual_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d q : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (legal w r s a b c d q)) :
    Derives Γ (existsState w r s a b c d q) := by
  have he := SyntaxForests.exists_forest hZ 7 w (seven r s a b c d q) hw (SyntaxMixedFormulaState.legal_inputs w r s a b c d q hl)
  let H := (Formula.mem (Fin.last m) w.castSucc).conj
    (raised_coords% cell 1 (w r s a b c d q) (Fin.last m))
  let Δ := Context.add H (Context.image Formula.raise Γ)
  change Derives Γ (.ex H) at he
  apply Derives.exE he
  carry_facts Δ via (under · H) with [hl ⇒ hl1 normalize [Formula.raise, legal_rename]]
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have ho : Derives Δ (raised_coords% existsState 1 (w r s a b c d q)) := by
    apply Derives.exI (Fin.last m)
    simp only [Formula.instantiate, Formula.rename, state_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI (.conjL hH) (.conjI (.conjR hH) hl1)
  simpa only [Formula.raise, existsState_rename] using ho

end PPAC.Migration.Internal.SyntaxMixedFormulaStateExistence
