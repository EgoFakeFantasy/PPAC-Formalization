import PPAC.Migration.Internal.LogicalAbstractAllQueries
import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑21嵌套数值头的完整构造子正规式；7个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule21Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

derive_logical_head_from ObjectLogicalAxiom.rule21.head arity 5 witnesses 7

end PPAC.Migration.Internal.LogicalRule21Head
