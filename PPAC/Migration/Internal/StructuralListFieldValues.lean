import PPAC.Migration.Internal.RawCodeGetValues
import PPAC.Migration.Internal.StructuralListFieldSyntax

/-! 全内部自然索引的实际字段值存在、ω值域及全候选唯一性；种子可为任意内部集合。 -/
namespace PPAC.Migration.Internal.StructuralListFieldValues
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListFieldSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y : Fin m)
    (hw : Derives Γ (omega w)) (hy : Derives Γ (field w n i y)) : Derives Γ (.mem y w) := by
  with_zf hZ as hZ1 : obtain_object [change] T := (iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj (step true w.castSucc (Fin.last m) y.castSucc)
    from hy in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw T
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  exact StructuralListProjection.range_point hZ1 true _ _ _ hw1 (.conjR hT)

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y z : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (hy : Derives Γ (field w n i y)) (hz : Derives Γ (field w n i z)) : Derives Γ (.equal y z) := by
  obtain_object [change] T := (iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj (step true w.castSucc (Fin.last m) y.castSucc)
    from hy in Ξ : Γ
  have hz1 : Derives Ξ (field w.castSucc n.castSucc i.castSucc z.castSucc) := by simpa only [Formula.raise, field_rename] using under hz T
  with_zf (ZFContext.under hZ T) as hZ2 : obtain_object [change] U := (iteration false w.castSucc.castSucc n.castSucc.castSucc i.castSucc.castSucc (Fin.last (m+1))).conj
    (step true w.castSucc.castSucc (Fin.last (m+1)) z.castSucc.castSucc) from hz1 in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under (under hw T) U
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  carry_facts Δ via (under · U) with [hT ⇒ hT2 normalize [T, Formula.raise, Formula.rename, iteration_rename, step_rename]]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heq := StructuralListIterationTransport.unique hZ2 false _ _ _ _ _ hw2 (under (under hi T) U) (.conjL hT2) (.conjL hU)
  have hStep := StructuralListIterationTransport.step_input_subst true _ _ _ _ heq (.conjR hT2)
  exact StructuralListProjection.functional_point hZ2 true _ _ _ _ hw2 hStep (.conjR hU)

use_formula_proofs RawCodeGetValues.exists_value [existsGet => existsField,
  intro_get => intro_field, existsGet_rename => existsField_rename,
  RawCodeIterationTransport => StructuralListIterationTransport,
  RawCodeProjection => StructuralListProjection]
end PPAC.Migration.Internal.StructuralListFieldValues
