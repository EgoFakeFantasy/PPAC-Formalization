import PPAC.Migration.Internal.ProjectionExprQuery
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.PureSyntaxFormulaInduction

/-! 原Expr语法查询的真实EX行见证；接受定义仅使用原纯闭轨迹，无类型预言机。 -/
namespace PPAC.Migration.Internal.PureSyntaxExprQuery
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

def query {m a} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) : Formula m := .ex
  ((graph e w.castSucc (fun i => (env i).castSucc) (Fin.last m)).conj (PureSyntaxTrace.condition w.castSucc (Fin.last m)))

source_relation rowQuery {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) via ρ :=
  ⟪∃ x, SyntaxNodeSyntax.constructor(k, tag, w, xs, x) ∧ PureSyntaxTrace.condition(w, x)⟫

derive_rename query {m a l} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) (ρ : Fin m → Fin l) by
  simp only [query, Formula.rename, graph_rename, PureSyntaxTrace.condition_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs ProjectionExprQuery.constructor_query_iff [
  ProjectionTraceSyntax => PureSyntaxTrace]

end PPAC.Migration.Internal.PureSyntaxExprQuery
