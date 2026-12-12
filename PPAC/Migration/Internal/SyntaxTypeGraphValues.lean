import PPAC.Migration.Internal.SyntaxTypeEvaluationUnique

/-! 任意内部原序数递归图的每条边，恰为相应索引的实际后继域类型状态求值。 -/
namespace PPAC.Migration.Internal.SyntaxTypeGraphValues
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxTypeEvaluationSyntax SyntaxTypeRecursionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs SyntaxTypeGraphValues.against_data {
theorem against_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f d n y u s g : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (graph w c f d))
    (hy : Derives Γ (edge f n y)) (hu : Derives Γ (data w c s g n u)) : Derives Γ (.equal y u) := by
  exact GraphProperties.single_valued f d n y u (ZFContext.arithmetic hZ).base.extensionality (.conjL hf) hy
    (OrdinalEvaluation.edge_of_data matrix _ hZ (SyntaxTypeRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
      f d n u s g hd hn hf hu)
}

formula_proofs SyntaxTypeGraphValues.against_value {
theorem against_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f d n y u : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (graph w c f d))
    (hy : Derives Γ (edge f n y)) (hu : Derives Γ (evaluation w c n u)) : Derives Γ (.equal y u) := by
  rw [SyntaxTypeEvaluationUnique.evaluation_eq] at hu
  exact GraphProperties.single_valued f d n y u (ZFContext.arithmetic hZ).base.extensionality (.conjL hf) hy
    (OrdinalEvaluation.edge_of_value matrix _ hZ (SyntaxTypeRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
      f d n u hd hn hf hu)
}

formula_proofs SyntaxTypeGraphValues.value_of_edge {
theorem value_of_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f d n y : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (graph w c f d))
    (hy : Derives Γ (edge f n y)) : Derives Γ (evaluation w c n y) := by
  rw [SyntaxTypeEvaluationUnique.evaluation_eq]
  exact OrdinalEvaluation.value_of_edge matrix _ hZ (SyntaxTypeRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    f d n y hd hn hf hy (OrdinalEvaluation.exists_value matrix _ hZ n (OrdinalRestriction.member d n hd hn)
      (SyntaxTypeRecursors.all_unique hZ w c))
}

formula_proofs SyntaxTypeGraphValues.edge_of_data {
theorem edge_of_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f d n y s g : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (graph w c f d))
    (hy : Derives Γ (data w c s g n y)) : Derives Γ (edge f n y) := by
  exact OrdinalEvaluation.edge_of_data matrix _ hZ (SyntaxTypeRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    f d n y s g hd hn hf hy
}

formula_proofs SyntaxTypeGraphValues.edge_of_value {
theorem edge_of_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f d n y : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (graph w c f d))
    (hy : Derives Γ (evaluation w c n y)) : Derives Γ (edge f n y) := by
  rw [SyntaxTypeEvaluationUnique.evaluation_eq] at hy
  exact OrdinalEvaluation.edge_of_value matrix _ hZ (SyntaxTypeRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    f d n y hd hn hf hy
}
end PPAC.Migration.Internal.SyntaxTypeGraphValues
