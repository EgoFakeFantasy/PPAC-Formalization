import PPAC.Migration.Internal.FormulaTransformEvaluationSyntax

/-! 独立编译公式程序的实际内部递归／求值接口；没有外部语法树或标准性前提。 -/
namespace PPAC.Migration.Internal.FormulaTransformExecutionSyntax
open Source SourceAlgebra SourceLogic FormulaTransformHistorySyntax FormulaTransformEvaluationSyntax

def body {m} (w r s a b c d n q : Fin m) : Formula (m+1) :=
  (evaluation w.castSucc n.castSucc (Fin.last m)).conj
    (contains w.castSucc (Fin.last m) r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc)

def executed {m} (w r s a b c d n q : Fin m) : Formula m := (Formula.mem n w).conj (.ex (body w r s a b c d n q))

derive_rename executed {m k} (w r s a b c d n q) with ρ using
  [body, Formula.rename, evaluation_rename, contains_rename, Formula.liftRen, Fin.lastCases_last,
   Fin.lastCases_castSucc]
end PPAC.Migration.Internal.FormulaTransformExecutionSyntax
