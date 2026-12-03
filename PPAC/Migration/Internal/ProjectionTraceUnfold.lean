import PPAC.Migration.Internal.ProjectionTraceSet

/-! 全部原投影轨迹根的实际集合仍对原七规则表闭合，并给出无外部有限性前提的原一步展开。 -/
namespace PPAC.Migration.Internal.ProjectionTraceUnfold
open Source SourceAlgebra SourceLogic ProjectionTraceSetSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem condition_step {m} {Γ : Context m} (w V r : Fin m) (hv : Derives Γ (value w V))
    (ht : Derives Γ (ProjectionTraceSyntax.condition w r)) : Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r V) := by
  obtain_object B := ProjectionTraceSyntax.witness w.castSucc r.castSucc (Fin.last m) from ht in Δ : Γ
  have hv1 : Derives Δ (value w.castSucc V.castSucc) := of_eq (value_rename w V Fin.castSucc) (under hv B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hi := ProjectionTraceSet.subtrace_included _ _ _ hv1 (.conjL hB) (.conjR (.conjR hB))
  have hs := ProjectionTraceSyntax.closed_at _ _ _ (.conjR (.conjR hB)) (.conjL (.conjR hB))
  exact of_eq (HornStepSyntax.step_rename YesMetaZFC.Automation.ObjectProjection.rules w r V Fin.castSucc).symm (HornTraceMonotone.step YesMetaZFC.Automation.ObjectProjection.rules _ _ _ _ hi hs)

end PPAC.Migration.Internal.ProjectionTraceUnfold
