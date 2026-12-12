import PPAC.Migration.Internal.SyntaxMixedFormulaRecursors

/-! 混合替换状态求值保留实际后继域、完整原递归图和索引真边；全部见证在对象层。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationSyntax
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax
open SyntaxMixedFormulaRecursionSyntax

def data {m} (w s f n y : Fin m) : Formula m := (successor s n).conj ((graph w f s).conj (edge f n y))

def evaluation {m} (w n y : Fin m) : Formula m := .ex (.ex
  (data w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc))

def existsValue {m} (w n : Fin m) : Formula m := .ex (evaluation w.castSucc n.castSucc (Fin.last m))

derive_rename data {m k} (w d f n y) with s using [Formula.rename, successor_rename, graph_rename, edge_rename]

use_formula_proofs EvaluationSyntax.evaluation_rename []
end PPAC.Migration.Internal.SyntaxMixedFormulaEvaluationSyntax
