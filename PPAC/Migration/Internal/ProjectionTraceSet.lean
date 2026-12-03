import PPAC.Migration.Internal.ProjectionTraceSetSyntax

/-! ZF内实际取得全部原投影轨迹根集合，并包含每个内部闭轨迹；不选择外部轨迹函数。 -/
namespace PPAC.Migration.Internal.ProjectionTraceSet
open Source SourceAlgebra SourceLogic ProjectionTraceSetSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) : Derives Γ (existsValue w) := by
  have hh := MinimalInstances.separation_instance ProjectionTraceSetSyntax.matrix (one w) w (ZFContext.separation hZ ProjectionTraceSetSyntax.matrix)
  have hm : ReplacementPredicates.paramsUp (one w) = one w.castSucc := rfl
  exact of_eq (by simp only [MinimalPredicates.separationExists, existsValue, value, hm]) hh

theorem condition_natural {m} {Γ : Context m} (w r : Fin m)
    (hc : Derives Γ (ProjectionTraceSyntax.condition w r)) : Derives Γ (.mem r w) := by
  obtain_object hB : B := ProjectionTraceSyntax.witness w.castSucc r.castSucc (Fin.last m) from hc in Δ : Γ
  exact .impE (RestrictionSyntax.subset_at _ _ _ (.conjL hB)) (.conjL (.conjR hB))

theorem member_iff {m} {Γ : Context m} (w V r : Fin m) (hv : Derives Γ (value w V)) :
    Derives Γ ((Formula.mem r V).iff (ProjectionTraceSyntax.condition w r)) := by
  have he := value_at w V r hv
  apply Derives.conjI
  · apply Derives.impI
    exact .conjR (.impE (add (.conjL he) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    have hc : Derives (Context.add (ProjectionTraceSyntax.condition w r) Γ) (ProjectionTraceSyntax.condition w r) := .hyp (Or.inl rfl)
    exact .impE (add (.conjR he) _) (.conjI (condition_natural w r hc) hc)

theorem subtrace_included {m} {Γ : Context m} (w V R : Fin m) (hv : Derives Γ (value w V))
    (hs : Derives Γ (RestrictionSyntax.subset R w)) (hc : Derives Γ (ProjectionTraceSyntax.closed w R)) :
    Derives Γ (RestrictionSyntax.subset R V) := by
  assume_object [1] M : Formula.mem (Fin.last m) R.castSucc in_context Δ := (Context.image Formula.raise Γ)
  move_facts (under · M) with [hv => hv1 : value_rename, hs => hs1 : RestrictionSyntax.subset_rename,
    hc => hc1 : ProjectionTraceSyntax.closed_rename]
  have hm : Derives Δ M := .hyp (Or.inl rfl)
  have ht := ProjectionTraceSyntax.intro_condition w.castSucc (Fin.last m) R.castSucc (.conjI hs1 (.conjI hm hc1))
  exact .impE (.conjR (member_iff _ _ _ hv1)) ht

end PPAC.Migration.Internal.ProjectionTraceSet
