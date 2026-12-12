import PPAC.Migration.Internal.OriginalNumericTermFiber

/-! 原运行输入／输出及结构Cons组件的正式等词替换。 -/
namespace PPAC.Migration.Internal.OriginalRunValueSubstitution
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

object_subst_rule run_input (kind : Nat) for OriginalTransformRowSyntax.run (kind)
    [w mode depth parameter input output] along input => replacement using he hr

object_subst_rule run_output (kind : Nat) for OriginalTransformRowSyntax.run (kind)
    [w mode depth parameter input output] along output => replacement using he hr

object_subst_rule cons_head for StructuralListSyntax.consCode () [w h t n] along h => replacement using he hc

object_subst_rule cons_tail for StructuralListSyntax.consCode () [w h t n] along t => replacement using he hc

end PPAC.Migration.Internal.OriginalRunValueSubstitution
