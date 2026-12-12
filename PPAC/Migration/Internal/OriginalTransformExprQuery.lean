import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.PureSyntaxExprQuery

/-! 原变换Expr查询的实际EX行见证；直接使用原完整变换规则轨迹。 -/
namespace PPAC.Migration.Internal.OriginalTransformExprQuery
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

def query {m a} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) : Formula m := .ex
  ((graph e w.castSucc (fun i => (env i).castSucc) (Fin.last m)).conj (HornLookupConditionSyntax.condition w.castSucc (Fin.last m)))

source_relation rowQuery {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) via ρ :=
  ⟪∃ x, SyntaxNodeSyntax.constructor(k, tag, w, xs, x) ∧ HornLookupConditionSyntax.condition(w, x)⟫

derive_rename query {m a l} (e : Expr a) (w : Fin m) (env : Fin a → Fin m) (ρ : Fin m → Fin l) by
  simp only [query, Formula.rename, graph_rename, HornLookupConditionSyntax.condition_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs ProjectionExprQuery.constructor_query_iff [
  ProjectionTraceSyntax => HornLookupConditionSyntax]

/-- Evaluate the five fields of a transform query. The parameter is an expression so
    the same derivation handles both a variable and the zero parameter. -/
theorem transform_query_iff {m a} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (mode : Nat)
    (parameter : Expr a) (input output : Fin a) (w z modeCode value : Fin m) (env : Fin a → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat a w env))
    (hz : Derives Γ (OmegaSyntax.empty z)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral mode modeCode))
    (hp : Derives Γ (graph parameter w env value)) :
    Derives Γ ((query (Expr.node (.literal 3) [.literal mode, .literal 0, parameter, .var input, .var output]) w env).iff
      (OriginalTransformRowSyntax.run 3 w modeCode z value (env input) (env output))) := by
  have varGraph (j : Fin a) : Derives Γ (graph (.var j) w env (env j)) :=
    .conjI (environmentNat_at w env hn j) (.eqRefl _)
  have h := constructor_query_iff hZ 5 3
    (HornRowFields.five (.literal mode) (.literal 0) parameter (.var input) (.var output)) w env
    (HornRowFields.five modeCode z value (env input) (env output)) hw hn
    (fun i => Fin.cases hm (fun j => Fin.cases hz (fun k => Fin.cases hp
      (fun l => Fin.cases (varGraph input) (fun _ => varGraph output) l) k) j) i)
  simpa only [rowQuery, OriginalTransformRowSyntax.run, OriginalTransformRowSyntax.row, FreeWeakenResultSyntax.five_map] using! h

end PPAC.Migration.Internal.OriginalTransformExprQuery
