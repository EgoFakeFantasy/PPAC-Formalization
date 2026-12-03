import PPAC.Migration.Internal.OriginalRuleHeadVariables
import PPAC.Migration.Internal.OriginalArgumentsDispatch

/-! 原nil/cons的实际存在赋值与原前提轨迹引入；两个任意内部子轨迹可组合。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsTraceRules
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornUniversalTraceRules
open YesMetaZFC.Automation.ObjectHorn (Expr)
open YesMetaZFC.Automation.ObjectSyntaxTransform

def headPremise : Expr 7 := row 1 (.var 0) (.var 1) (.var 2) (.var 3) (.var 5)

def tailPremise : Expr 7 := row 2 (.var 0) (.var 1) (.var 2) (.var 4) (.var 6)

end PPAC.Migration.Internal.OriginalArgumentsTraceRules
