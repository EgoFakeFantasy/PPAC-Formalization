import PPAC.Migration.Internal.HornTraceExtension
import PPAC.Migration.Internal.ProjectionTraceRules

/-! 原Pairing/Union为原七规则闭轨迹实际插入根行。 -/
namespace PPAC.Migration.Internal.ProjectionTraceExtension
open Source SourceAlgebra SourceLogic ProjectionTraceSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem closed {m} {Γ : Context m} (w R r S : Fin m)
    (hc : Derives Γ (ProjectionTraceSyntax.closed w R)) (hr : Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R))
    (hi : Derives Γ (InsertSyntax.insert S R r)) : Derives Γ (ProjectionTraceSyntax.closed w S) := by
  assume_object [1] M : Formula.mem (Fin.last m) S.castSucc in_context Δ := (Context.image Formula.raise Γ)
  move_facts (under · M) with [hi => hi1 : InsertSyntax.insert_rename, hc => hc1 : ProjectionTraceSyntax.closed_rename,
    hr => hr1 : HornStepSyntax.step_rename]
  have hs1 := HornTraceExtension.includes _ _ _ hi1
  apply Derives.disjE (InsertLogic.member_cases _ _ _ _ hi1 (.hyp (Or.inl rfl)))
  · exact HornTraceMonotone.step YesMetaZFC.Automation.ObjectProjection.rules _ _ _ _ (add hs1 _) (closed_at _ _ _ (add hc1 _) (.hyp (Or.inl rfl)))
  · exact ProjectionTraceRules.step_subst_row _ _ _ _ (eq_symm (.hyp (Or.inl rfl)))
      (HornTraceMonotone.step YesMetaZFC.Automation.ObjectProjection.rules _ _ _ _ (add hs1 _) (add hr1 _))

theorem witness {m} {Γ : Context m} (w R r S : Fin m)
    (hs : Derives Γ (RestrictionSyntax.subset R w)) (hn : Derives Γ (.mem r w))
    (hc : Derives Γ (ProjectionTraceSyntax.closed w R)) (hr : Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R))
    (hi : Derives Γ (InsertSyntax.insert S R r)) : Derives Γ (ProjectionTraceSyntax.witness w r S) :=
  .conjI (HornTraceExtension.subset w R r S hs hn hi) (.conjI (InsertLogic.new_member _ _ _ hi) (closed w R r S hc hr hi))

theorem condition {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R r : Fin m)
    (hs : Derives Γ (RestrictionSyntax.subset R w)) (hn : Derives Γ (.mem r w))
    (hc : Derives Γ (ProjectionTraceSyntax.closed w R)) (hr : Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R)) :
    Derives Γ (ProjectionTraceSyntax.condition w r) := by
  have he := InsertExistence.exists_insert R r (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union
  obtain_object B := InsertSyntax.insert (Fin.last m) R.castSucc r.castSucc from he in Δ : Γ
  have hs1 : Derives Δ (RestrictionSyntax.subset R.castSucc w.castSucc) := of_eq (RestrictionSyntax.subset_rename R w Fin.castSucc) (under hs B)
  have hn1 : Derives Δ (.mem r.castSucc w.castSucc) := under hn B
  move_facts (under · B) with [hc => hc1 : ProjectionTraceSyntax.closed_rename, hr => hr1 : HornStepSyntax.step_rename]
  exact of_eq (condition_rename w r Fin.castSucc).symm
    (intro_condition _ _ _ (witness _ _ _ _ hs1 hn1 hc1 hr1 (.hyp (Or.inl rfl))))

end PPAC.Migration.Internal.ProjectionTraceExtension
