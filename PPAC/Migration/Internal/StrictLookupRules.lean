import PPAC.Migration.Internal.StrictLookupSyntax

/-! 严格查表在零和原Cons后继上的准确操作方程，索引遍历全部内部ω。 -/
namespace PPAC.Migration.Internal.StrictLookupRules
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax StructuralListProjectionSyntax StrictLookupSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem zero_selected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n z y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ ((returned w n z y).iff (selected true w n y)) := by
  apply Derives.conjImpI
  · let R := returned w n z y
    obtain_objects 1, T := body w n z y in Δ : (Context.add R Γ)
      via (Derives.exE (p := T) (.hyp (Or.inl rfl)))
    have hz1 : Derives Δ (empty z.castSucc) := of_eq (empty_rename z Fin.castSucc) (under (add hz R) T)
    have hT : Derives Δ T := .hyp (Or.inl rfl)
    have heq := StructuralListProjectionRecursion.iteration_zero false w.castSucc n.castSucc z.castSucc (Fin.last m) hz1 (.conjL hT)
    exact of_eq (selected_rename true w n y Fin.castSucc).symm
      (selected_input_subst true w.castSucc (Fin.last m) n.castSucc y.castSucc heq (.conjR hT))
  · exact intro_returned w n z y n (add (StructuralListPositionLogic.zero_value hZ false w n z hw hz) _) (.hyp (Or.inl rfl))

model_theorem successor_forward ⟪strictLookupBounds⟫ (hy : Derives Γ (returned w n s y)) : Derives Γ (returned w t r y) := by
  with_zf hZ as hZ1 : obtain_object [change] T := (iteration false w.castSucc n.castSucc s.castSucc (Fin.last m)).conj (selected true w.castSucc (Fin.last m) y.castSucc)
    from hy in Δ : Γ
  move_facts (under · T) with [hw => hw1, hs => hs1 : successor_rename, hc => hc1]
  have hst : Derives Δ (step false w.castSucc n.castSucc t.castSucc) := .disjL (StructuralListProjection.selected_cons false _ _ _ _ (under hh T) (under ht T) hc1)
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  have htail := StructuralListShift.shift_forward hZ1 false _ _ _ _ _ _ hw1 (under hr T) hs1 hst (.conjL hT)
  close_raised [returned_rename] from intro_returned _ _ _ _ _ htail (.conjR hT)

model_theorem successor_backward ⟪strictLookupBounds⟫ (hy : Derives Γ (returned w t r y)) : Derives Γ (returned w n s y) := by
  with_zf hZ as hZ1 : obtain_object [change] T := (iteration false w.castSucc t.castSucc r.castSucc (Fin.last m)).conj (selected true w.castSucc (Fin.last m) y.castSucc)
    from hy in Δ : Γ
  move_facts (under · T) with [hw => hw1, hs => hs1 : successor_rename, hc => hc1]
  have hst : Derives Δ (step false w.castSucc n.castSucc t.castSucc) := .disjL (StructuralListProjection.selected_cons false _ _ _ _ (under hh T) (under ht T) hc1)
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  have htail := StructuralListShift.shift_backward hZ1 false _ _ _ _ _ _ hw1 (under hr T) hs1 hst (.conjL hT)
  close_raised [returned_rename] from intro_returned _ _ _ _ _ htail (.conjR hT)

model_theorem successor_iff ⟪strictLookupBounds⟫ :
    Derives Γ ((returned w n s y).iff (returned w t r y)) := by
  apply Derives.conjImpI
  · exact successor_forward (ZFContext.add hZ _) _ _ _ _ _ _ _ (add hw _) (add hh _) (add ht _) (add hr _) (add hs _) (add hc _) (.hyp (Or.inl rfl))
  · exact successor_backward (ZFContext.add hZ _) _ _ _ _ _ _ _ (add hw _) (add hh _) (add ht _) (add hr _) (add hs _) (add hc _) (.hyp (Or.inl rfl))
end PPAC.Migration.Internal.StrictLookupRules
