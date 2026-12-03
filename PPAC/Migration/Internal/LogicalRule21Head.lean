import PPAC.Migration.Internal.LogicalAbstractAllQueries
import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑21嵌套数值头的完整构造子正规式；7个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule21Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 5 0 7 :=
  .bind ⟨21, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 3, .arg 4]⟩ <|
  .bind ⟨9, [.prior 0]⟩ <|
  .bind ⟨9, [.arg 3]⟩ <|
  .bind ⟨9, [.arg 4]⟩ <|
  .bind ⟨7, [.prior 1, .prior 0]⟩ <|
  .bind ⟨7, [.prior 3, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 6, .prior 0]⟩

derive_logical_head program for ObjectLogicalAxiom.rule21.head arity 5 witnesses 7

end PPAC.Migration.Internal.LogicalRule21Head
