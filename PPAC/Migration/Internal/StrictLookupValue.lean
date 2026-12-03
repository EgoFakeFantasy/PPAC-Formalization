import PPAC.Migration.Internal.StrictLookupValueSyntax

/-! 严格查表的全内部单值性、合法域存在唯一、越界拒绝和原替换表字段对应。 -/
namespace PPAC.Migration.Internal.StrictLookupValue
open Source SourceAlgebra SourceLogic OmegaSyntax StrictLookupSyntax StrictLookupValueSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem output_natural {m} {Γ : Context m} (w n i y : Fin m) (hy : Derives Γ (returned w n i y)) :
    Derives Γ (.mem y w) := by
  obtain_object hB : B := StrictLookupSyntax.body w n i y from hy in Δ : Γ
  exact StructuralListProjection.selected_range true w.castSucc (Fin.last m) y.castSucc (.conjR hB)

theorem in_range_field_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n r i y : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (StructuralListLengthSyntax.hasLength w n r)) (hi : Derives Γ (.mem i r)) :
    Derives Γ ((returned w n i y).iff (StructuralListFieldSyntax.field w n i y)) := by
  have hiW := StructuralListTraceOrder.member_member hZ w i r hw (StructuralListLengthBasic.length_member w n r hl) hi
  have hh := StrictLookupDomainInduction.at_length hZ w n r i y hw hl hiW
  apply Derives.conjI
  · apply Derives.impI
    exact .conjR (.impE (add (.conjL hh) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR hh) _) (.conjI (add hi _) (.hyp (Or.inl rfl)))

end PPAC.Migration.Internal.StrictLookupValue
