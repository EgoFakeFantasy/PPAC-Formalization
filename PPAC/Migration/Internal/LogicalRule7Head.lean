import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑7嵌套数值头的完整构造子正规式；2个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule7Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 1 0 2 :=
  .bind ⟨7, []⟩ <|
  .bind ⟨1, []⟩ <|
  .root ⟨0, [.arg 0, .prior 1, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule7.head arity 1 witnesses 2

end PPAC.Migration.Internal.LogicalRule7Head
