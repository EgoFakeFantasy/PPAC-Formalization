import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑14嵌套数值头的完整构造子正规式；3个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule14Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 3 0 3 :=
  .bind ⟨14, [.arg 1, .arg 2]⟩ <|
  .bind ⟨6, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 1, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 2, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule14.head arity 3 witnesses 3

end PPAC.Migration.Internal.LogicalRule14Head
