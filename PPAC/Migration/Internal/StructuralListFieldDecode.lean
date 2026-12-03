import PPAC.Migration.Internal.StructuralListFieldGraphFiber

/-! 有效内部列表实际解码为唯一长度和完整有序字段图；尚不宣称任意字段序列的逆编码往返。 -/
namespace PPAC.Migration.Internal.StructuralListFieldDecode
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListLengthSyntax StructuralListFieldPairSyntax StructuralListFieldGraphSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem unique_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n l k g h : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (hasLength w n l)) (hk : Derives Γ (hasLength w n k))
    (hg : Derives Γ (fields w n l g)) (hh : Derives Γ (fields w n k h)) : Derives Γ ((Formula.equal l k).conj (.equal g h)) := by
  have heq := StructuralListLengthUnique.unique hZ w n l k hw hl hk
  have hhSame := graph_domain_subst w n k l h (eq_symm heq) (.conjL (.conjR hh))
  exact .conjI heq (StructuralListFieldGraphFiber.unique hZ w n l g h (.conjL (.conjR hg)) hhSame)

theorem at_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n l : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (hasLength w n l)) : Derives Γ (fieldsFiber w n l) :=
  StructuralListFieldGraphFiber.exists_unique hZ w n l hw (StructuralListLengthBasic.length_member w n l hl)
end PPAC.Migration.Internal.StructuralListFieldDecode
