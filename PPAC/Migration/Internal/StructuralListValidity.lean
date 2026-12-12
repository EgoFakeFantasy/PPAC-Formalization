import PPAC.Migration.Internal.StructuralListTraceAppend

/-! 纯对象内部轨迹的Nil/Cons实际闭包及范围；反向解码另行验收。 -/
namespace PPAC.Migration.Internal.StructuralListValidity
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax StructuralListTraceSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem cons_valid {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t n : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (valid w t))
    (hc : Derives Γ (consCode w h t n)) : Derives Γ (valid w n) := by
  with_zf hZ as hZ5 : obtain_objects 5, V := validBody w t in Δ : Γ
    via (eliminate_valid w t _ ht)
  have hw5 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under_five hw V
  have hc5 : Derives Δ (raised_coords% consCode 5 (w h t n)) := by
    simpa only [Formula.raise, consCode_rename] using under_five hc V
  have hV : Derives Δ V := .hyp (Or.inl rfl)
  close_raised [valid_rename] from StructuralListTraceAppend.extend_valid hZ5 _ _ _ _ _ _ _ _ _ hw5 (under_five hh V) hV hc5

theorem range {m} {Γ : Context m} (w n : Fin m) (hn : Derives Γ (valid w n)) : Derives Γ (.mem n w) := by
  obtain_objects 5, V := validBody w n in Δ : Γ
    via (eliminate_valid w n _ hn) recording hV
  exact StructuralListTraceProperties.range _ _ _ _ _ _ _ hV
end PPAC.Migration.Internal.StructuralListValidity
