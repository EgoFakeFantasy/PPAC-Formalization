import PPAC.Migration.Internal.SyntaxMixedFormulaOperatorSyntax

/-! 一个原Separation实例实际构造唯一自然状态集合；集合外延性证明总单值性和真实状态纤维。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOperatorExistence
open Source SourceAlgebra SourceLogic PairSyntax RestrictionSyntax PowerSetSyntax SyntaxAtomSyntax SyntaxMixedFormulaOperatorSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n h : Fin m) : Derives Γ (existsValue w n h) := by
  have he := MinimalInstances.separation_instance selectionMatrix (three w n h) w (ZFContext.separation hZ selectionMatrix)
  have hmap : paramsUp (three w n h) = three w.castSucc n.castSucc h.castSucc := three_map w n h Fin.castSucc
  simpa only [MinimalPredicates.separationExists, existsValue, value, hmap] using he

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n h v t : Fin m)
    (hv : Derives Γ (value w n h v)) (ht : Derives Γ (value w n h t)) : Derives Γ (.equal v t) := by
  apply Derives.impE (extensionality_instance v t (ZFContext.arithmetic hZ).base.extensionality)
  apply Derives.allI
  have hv1 : Derives (Context.image Formula.raise Γ) (value w.castSucc n.castSucc h.castSucc v.castSucc) := by
    simpa only [Formula.raise, value_rename] using Derives.rename Fin.castSucc hv
  have ht1 : Derives (Context.image Formula.raise Γ) (value w.castSucc n.castSucc h.castSucc t.castSucc) := by
    simpa only [Formula.raise, value_rename] using Derives.rename Fin.castSucc ht
  have hvl := value_at _ _ _ _ (Fin.last m) hv1
  have htl := value_at _ _ _ _ (Fin.last m) ht1
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (add (.conjR htl) _) (.impE (add (.conjL hvl) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR hvl) _) (.impE (add (.conjL htl) _) (.hyp (Or.inl rfl)))
end PPAC.Migration.Internal.SyntaxMixedFormulaOperatorExistence
