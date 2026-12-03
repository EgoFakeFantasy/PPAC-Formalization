import PPAC.Migration.Internal.StructuralListFieldSyntax

/-! 全内部自然索引的实际字段值存在、ω值域及全候选唯一性；种子可为任意内部集合。 -/
namespace PPAC.Migration.Internal.StructuralListFieldValues
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListFieldSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y : Fin m)
    (hw : Derives Γ (omega w)) (hy : Derives Γ (field w n i y)) : Derives Γ (.mem y w) := by
  obtain_object [change] T := (iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj (step true w.castSucc (Fin.last m) y.castSucc)
    from hy in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ T
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw T
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  exact StructuralListProjection.range_point hZ1 true _ _ _ hw1 (.conjR hT)

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y z : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (hy : Derives Γ (field w n i y)) (hz : Derives Γ (field w n i z)) : Derives Γ (.equal y z) := by
  obtain_object [change] T := (iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj (step true w.castSucc (Fin.last m) y.castSucc)
    from hy in Ξ : Γ
  have hz1 : Derives Ξ (field w.castSucc n.castSucc i.castSucc z.castSucc) := by simpa only [Formula.raise, field_rename] using under hz T
  let U := (iteration false w.castSucc.castSucc n.castSucc.castSucc i.castSucc.castSucc (Fin.last (m+1))).conj
    (step true w.castSucc.castSucc (Fin.last (m+1)) z.castSucc.castSucc)
  let Δ := Context.add U (Context.image Formula.raise Ξ)
  change Derives Ξ (.ex U) at hz1
  apply Derives.exE (p := U) hz1
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under (ZFContext.under hZ T) U
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under (under hw T) U
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hT2 : Derives Δ ((iteration false w.castSucc.castSucc n.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc).conj
      (step true w.castSucc.castSucc (Fin.last m).castSucc y.castSucc.castSucc)) := by
    simpa only [T, Formula.raise, Formula.rename, iteration_rename, step_rename] using under hT U
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heq := StructuralListIterationTransport.unique hZ2 false _ _ _ _ _ hw2 (under (under hi T) U) (.conjL hT2) (.conjL hU)
  have hStep := StructuralListIterationTransport.step_input_subst true _ _ _ _ heq (.conjR hT2)
  exact StructuralListProjection.functional_point hZ2 true _ _ _ _ hw2 hStep (.conjR hU)

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) : Derives Γ (existsField w n i) := by
  have ht := StructuralListIterationTransport.exists_value hZ false w n i hw hi
  obtain_object [change] T := iteration false w.castSucc n.castSucc i.castSucc (Fin.last m) from ht in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ T
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw T
  have hy := StructuralListProjection.exists_step true w.castSucc (Fin.last m) hw1
  obtain_object [change] Y := step true w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) from hy in Δ : Ξ
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under hZ1 Y
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw1 Y
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hT2 : Derives Δ (iteration false w.castSucc.castSucc n.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc) := by
    simpa only [T, Formula.raise, iteration_rename] using under hT Y
  have hY : Derives Δ Y := .hyp (Or.inl rfl)
  have hnat := StructuralListProjection.range_point hZ2 true _ _ _ hw2 hY
  have hf := intro_field _ _ _ _ _ hT2 hY
  have hout := intro_exists _ _ _ _ hnat hf
  simpa only [Formula.raise, existsField_rename] using hout
end PPAC.Migration.Internal.StructuralListFieldValues
