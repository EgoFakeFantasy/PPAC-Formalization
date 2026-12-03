import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑10嵌套数值头的完整构造子正规式；5个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule10Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 2 0 5 :=
  .bind ⟨10, [.arg 1]⟩ <|
  .bind ⟨4, [.arg 1]⟩ <|
  .bind ⟨0, []⟩ <|
  .bind ⟨7, [.prior 1, .prior 0]⟩ <|
  .bind ⟨7, [.arg 1, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 4, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule10.head arity 2 witnesses 5

end PPAC.Migration.Internal.LogicalRule10Head
