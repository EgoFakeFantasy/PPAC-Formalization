import PPAC.Migration.Internal.ProjectCompilerStateRows

/-! Existence and uniqueness of the set that represents a compiler state. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateExistence
open Source SourceAlgebra SourceLogic PairSyntax RestrictionSyntax PowerSetSyntax SyntaxAtomSyntax ProjectCompilerStateSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_state {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h : Fin m) : Derives Γ (existsState w c n h) := by
  have he := MinimalInstances.separation_instance selectionMatrix (three w n h) c (ZFContext.separation hZ selectionMatrix)
  have hmap : paramsUp (three w n h) = three w.castSucc n.castSucc h.castSucc := three_map w n h Fin.castSucc
  simpa only [MinimalPredicates.separationExists, existsState, state, hmap] using he

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h v t : Fin m)
    (hv : Derives Γ (state w c n h v)) (ht : Derives Γ (state w c n h t)) : Derives Γ (.equal v t) := by
  apply Derives.impE (extensionality_instance v t (ZFContext.arithmetic hZ).base.extensionality)
  apply Derives.allI
  have hv1 : Derives (Context.image Formula.raise Γ) (state w.castSucc c.castSucc n.castSucc h.castSucc v.castSucc) := by
    simpa only [Formula.raise, state_rename] using Derives.rename Fin.castSucc hv
  have ht1 : Derives (Context.image Formula.raise Γ) (state w.castSucc c.castSucc n.castSucc h.castSucc t.castSucc) := by
    simpa only [Formula.raise, state_rename] using Derives.rename Fin.castSucc ht
  have hvl := state_at _ _ _ _ _ (Fin.last m) hv1
  have htl := state_at _ _ _ _ _ (Fin.last m) ht1
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (add (.conjR htl) _) (.impE (add (.conjL hvl) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR hvl) _) (.impE (add (.conjL htl) _) (.hyp (Or.inl rfl)))
end PPAC.Migration.Internal.ProjectCompilerStateExistence
