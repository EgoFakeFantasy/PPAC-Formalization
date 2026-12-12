import PPAC.Migration.Internal.LogicalInstantiateAllQueries
import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑20嵌套数值头的完整构造子正规式；3个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule20Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

derive_logical_head_from ObjectLogicalAxiom.rule20.head arity 4 witnesses 3

end PPAC.Migration.Internal.LogicalRule20Head
