import PPAC.Migration.Internal.OriginalFormulaRowGraph

/-! 实际变量标签的零字段节点对应；关系符号码不以宿主数值替代。 -/
namespace PPAC.Migration.Internal.OriginalFormulaScalarExpr
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open YesMetaZFC.Automation.ObjectHorn (Expr)

theorem scalar_graph {m a} {Γ : Context m} (i : Fin a) (w y : Fin m) (env : Fin a → Fin m)
    (hn : Derives Γ (environmentNat a w env)) (hy : Derives Γ (SyntaxNodeSyntax.scalar w (env i) y)) :
    Derives Γ (graph (Expr.node (.var i) []) w env y) := by
  have ht : Derives Γ (graph (.var i) w env (env i)) := .conjI (environmentNat_at w env hn i) (.eqRefl _)
  simpa only [List.ofFn_zero, SyntaxNodeSyntax.scalar] using HornExprForest.node_graph 0 (.var i) Fin.elim0 w (env i) y env Fin.elim0 ht (fun j => Fin.elim0 j) hy

end PPAC.Migration.Internal.OriginalFormulaScalarExpr
