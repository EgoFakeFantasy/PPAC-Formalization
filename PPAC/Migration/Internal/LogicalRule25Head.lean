import PPAC.Migration.Internal.LogicalInstantiateAllQueries
import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑25嵌套数值头的完整构造子正规式；4个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule25Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 6 0 4 :=
  .bind ⟨25, [.arg 1, .arg 2, .arg 3]⟩ <|
  .bind ⟨3, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 4, .arg 5]⟩ <|
  .bind ⟨7, [.prior 1, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 3, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule25.head arity 6 witnesses 4

end PPAC.Migration.Internal.LogicalRule25Head
