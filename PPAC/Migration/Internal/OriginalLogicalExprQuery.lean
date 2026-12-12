import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.LogicalTableRenaming

/-! 原logical查询的实际EX行见证；直接使用已验收准确27逻辑模式纯关系表。 -/
namespace PPAC.Migration.Internal.OriginalLogicalExprQuery
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

def query {m a} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) : Formula m := .ex
  ((graph e w.castSucc (fun i => (env i).castSucc) (Fin.last m)).conj (LogicalOriginalNodeSyntax.table w.castSucc (Fin.last m)))

source_relation rowQuery {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) via ρ :=
  ⟪∃ x, SyntaxNodeSyntax.constructor(k, tag, w, xs, x) ∧ LogicalOriginalNodeSyntax.table(w, x)⟫
  using [SyntaxNodeSyntax.constructor_rename, LogicalTableRenaming.table_rename]

derive_rename query {m a l} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) (ρ : Fin m → Fin l) by
  simp only [query, Formula.rename, graph_rename, LogicalTableRenaming.table_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs ProjectionExprQuery.constructor_query_iff [
  ProjectionTraceSyntax.condition => LogicalOriginalNodeSyntax.table,
  ProjectionTraceSyntax.condition_rename => LogicalTableRenaming.table_rename]

end PPAC.Migration.Internal.OriginalLogicalExprQuery
