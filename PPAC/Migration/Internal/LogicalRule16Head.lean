import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑16嵌套数值头的完整构造子正规式；7个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule16Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 4 0 7 :=
  .bind ⟨16, [.arg 1, .arg 2, .arg 3]⟩ <|
  .bind ⟨7, [.arg 1, .arg 3]⟩ <|
  .bind ⟨7, [.arg 2, .arg 3]⟩ <|
  .bind ⟨6, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.prior 0, .arg 3]⟩ <|
  .bind ⟨7, [.prior 2, .prior 0]⟩ <|
  .bind ⟨7, [.prior 4, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 6, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule16.head arity 4 witnesses 7

end PPAC.Migration.Internal.LogicalRule16Head
