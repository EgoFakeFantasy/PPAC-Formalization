import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑26嵌套数值头的完整构造子正规式；2个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule26Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 2 0 2 :=
  .bind ⟨26, [.arg 1]⟩ <|
  .bind ⟨3, [.arg 1, .arg 1]⟩ <|
  .root ⟨0, [.arg 0, .prior 1, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule26.head arity 2 witnesses 2

end PPAC.Migration.Internal.LogicalRule26Head
