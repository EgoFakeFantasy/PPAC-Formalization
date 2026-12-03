import PPAC.Migration.Internal.FormulaTransformOperatorCorrectness

/-! 独立编译公式程序的实际内部递归／求值接口；没有外部语法树或标准性前提。 -/
namespace PPAC.Migration.Internal.FormulaTransformRecursionSyntax
open Source SourceAlgebra SourceLogic FormulaTransformOperatorSyntax

def one {m} (w : Fin m) : Fin 1 → Fin m := fun _ => w

theorem one_map {m k} (w : Fin m) (ρ : Fin m → Fin k) : (fun i => ρ (one w i)) = one (ρ w) := rfl

def matrix : Formula (1+3) := value (0 : Fin 1).castSucc.castSucc.castSucc
  (Fin.last 1).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)

def graph {m} (w f d : Fin m) : Formula m := OrdinalRecursionSyntax.recursor matrix (one w) f d

def graphExists {m} (w d : Fin m) : Formula m := .ex (graph w.castSucc (Fin.last m) d.castSucc)

theorem matrix_operator {m} (ρ : Fin 1 → Fin m) (n h v : Fin m) :
    OrdinalRecursionSyntax.operator matrix ρ n h v = value (ρ 0) n h v := by
  simp only [OrdinalRecursionSyntax.operator, matrix, value_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename graph {m k} (w f d) with ρ using [OrdinalRecursionSyntax.recursor_rename, one_map]
end PPAC.Migration.Internal.FormulaTransformRecursionSyntax
