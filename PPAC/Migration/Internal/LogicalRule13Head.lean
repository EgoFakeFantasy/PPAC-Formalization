import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑13嵌套数值头的完整构造子正规式；3个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule13Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 3 0 3 :=
  .bind ⟨13, [.arg 1, .arg 2]⟩ <|
  .bind ⟨5, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.prior 0, .arg 2]⟩ <|
  .root ⟨0, [.arg 0, .prior 2, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule13.head arity 3 witnesses 3

end PPAC.Migration.Internal.LogicalRule13Head
