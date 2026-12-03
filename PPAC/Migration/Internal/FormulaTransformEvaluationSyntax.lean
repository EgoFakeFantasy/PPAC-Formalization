import PPAC.Migration.Internal.FormulaTransformRecursionSyntax

/-! 独立编译公式程序的实际内部递归／求值接口；没有外部语法树或标准性前提。 -/
namespace PPAC.Migration.Internal.FormulaTransformEvaluationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax
open FormulaTransformRecursionSyntax

def data {m} (w s f n y : Fin m) : Formula m := (successor s n).conj ((graph w f s).conj (edge f n y))

def evaluation {m} (w n y : Fin m) : Formula m := .ex (.ex
  (data w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc))

derive_rename data {m k} (w d f n y) with s using [Formula.rename, successor_rename, graph_rename, edge_rename]

theorem evaluation_rename {m k} (w n y : Fin m) (s : Fin m → Fin k) : (evaluation w n y).rename s = evaluation (s w) (s n) (s y) := by
  simp only [evaluation, Formula.rename, data_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.Internal.FormulaTransformEvaluationSyntax
