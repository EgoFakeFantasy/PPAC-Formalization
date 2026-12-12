import PPAC.Migration.Internal.StructuralTreeEncodeSyntax

/-! 每个内部自然标签和完整自然值序列实际产生唯一原树码；不预设已存在代码。 -/
namespace PPAC.Migration.Internal.StructuralTreeEncode
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralTreeOperatorSyntax StructuralTreeEncodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem raw_payload_subst {m} {Γ : Context m} (w tag p q n : Fin m) (he : Derives Γ (.equal p q))
    (hr : Derives Γ (StructuralNodeSyntax.raw w tag p n)) : Derives Γ (StructuralNodeSyntax.raw w tag q n) := by
  subst_object he in hr at_matrix
    (StructuralNodeSyntax.raw w.castSucc tag.castSucc (Fin.last m) n.castSucc) via [StructuralNodeSyntax.raw_rename]
end PPAC.Migration.Internal.StructuralTreeEncode
