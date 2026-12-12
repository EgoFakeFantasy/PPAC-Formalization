import PPAC.Migration.Internal.LookupTableOperatorExistence

/-! 独立编译查找程序的实际内部递归／求值接口；没有外部语法树或标准性前提。 -/
namespace PPAC.Migration.Internal.LookupTableRecursionSyntax
open Source SourceAlgebra SourceLogic LookupTableOperatorSyntax

def one {m} (w : Fin m) : Fin 1 → Fin m := fun _ => w

theorem one_map {m k} (w : Fin m) (ρ : Fin m → Fin k) : (fun i => ρ (one w i)) = one (ρ w) := rfl

def matrix : Formula (1+3) := value (0 : Fin 1).castSucc.castSucc.castSucc
  (Fin.last 1).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)

def recursors {m} (w : Fin m) : Formula m := OrdinalRecursionExistenceSyntax.allUnique matrix (one w)

source_relation graph {m k} (w f d : Fin m) via ρ := OrdinalRecursionSyntax.recursor matrix (one w) f d
  naturality_by simp only [graph, OrdinalRecursionSyntax.recursor_rename, one_map]

source_relation graphExists {m k} (w d : Fin m) via ρ := ⟪∃ x, graph(w, x, d)⟫

theorem matrix_operator {m} (ρ : Fin 1 → Fin m) (n h v : Fin m) :
    OrdinalRecursionSyntax.operator matrix ρ n h v = value (ρ 0) n h v := by
  simp only [OrdinalRecursionSyntax.operator, matrix, value_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

end PPAC.Migration.Internal.LookupTableRecursionSyntax
