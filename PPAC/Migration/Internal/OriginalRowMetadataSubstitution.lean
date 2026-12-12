import PPAC.Migration.Internal.OriginalArgumentsRowCases

/-! 原数值行及运行的对象等词传输；元数据相等不抽取宿主值。 -/
namespace PPAC.Migration.Internal.OriginalRowMetadataSubstitution
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

object_subst_rule row_mode (kind : Nat) for OriginalTransformRowSyntax.row (kind)
    [w mode depth parameter input output r] along mode => replacement using he hr

object_subst_rule row_depth (kind : Nat) for OriginalTransformRowSyntax.row (kind)
    [w mode depth parameter input output r] along depth => replacement using he hr

object_subst_rule row_parameter (kind : Nat) for OriginalTransformRowSyntax.row (kind)
    [w mode depth parameter input output r] along parameter => replacement using he hr

theorem row_fields {m} {Γ : Context m} (kind : Nat) (w mode depth parameter input output r M D P : Fin m)
    (hm : Derives Γ (.equal mode M)) (hd : Derives Γ (.equal depth D)) (hp : Derives Γ (.equal parameter P))
    (hr : Derives Γ (OriginalTransformRowSyntax.row kind w mode depth parameter input output r)) : Derives Γ (OriginalTransformRowSyntax.row kind w M D P input output r) :=
  row_parameter kind w M D parameter input output r P hp (row_depth kind w M depth parameter input output r D hd (row_mode kind w mode depth parameter input output r M hm hr))

object_subst_rule run_mode (kind : Nat) for OriginalTransformRowSyntax.run (kind)
    [w mode depth parameter input output] along mode => replacement using he hr

object_subst_rule run_depth (kind : Nat) for OriginalTransformRowSyntax.run (kind)
    [w mode depth parameter input output] along depth => replacement using he hr

object_subst_rule run_parameter (kind : Nat) for OriginalTransformRowSyntax.run (kind)
    [w mode depth parameter input output] along parameter => replacement using he hr

theorem run_fields {m} {Γ : Context m} (kind : Nat) (w mode depth parameter input output M D P : Fin m)
    (hm : Derives Γ (.equal mode M)) (hd : Derives Γ (.equal depth D)) (hp : Derives Γ (.equal parameter P))
    (hr : Derives Γ (OriginalTransformRowSyntax.run kind w mode depth parameter input output)) : Derives Γ (OriginalTransformRowSyntax.run kind w M D P input output) :=
  run_parameter kind w M D parameter input output P hp (run_depth kind w M depth parameter input output D hd (run_mode kind w mode depth parameter input output M hm hr))

end PPAC.Migration.Internal.OriginalRowMetadataSubstitution
