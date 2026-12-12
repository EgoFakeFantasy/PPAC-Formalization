import PPAC.Migration.Internal.SyntaxRenameOperatorMembership

/-! 完整重命名状态集合值算子及原序数递归接口；固定参数只有内部ω。 -/
namespace PPAC.Migration.Internal.SyntaxRenameRecursionSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameOperatorSyntax

formula_proofs RecursionSyntax.one {
  def one {m} (w : Fin m) : Fin 1 → Fin m := fun _ => w

  theorem one_map {m k} (w : Fin m) (ρ : Fin m → Fin k) : (fun i => ρ (one w i)) = one (ρ w) := rfl

  def matrix : Formula (1+3) := value (0 : Fin 1).castSucc.castSucc.castSucc
    (Fin.last 1).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)

  def recursors {m} (w : Fin m) : Formula m := OrdinalRecursionExistenceSyntax.allUnique matrix (one w)

  def graph {m} (w f d : Fin m) : Formula m := OrdinalRecursionSyntax.recursor matrix (one w) f d

  def graphExists {m} (w d : Fin m) : Formula m := .ex (graph w.castSucc (Fin.last m) d.castSucc)

  theorem matrix_operator {m} (ρ : Fin 1 → Fin m) (n h v : Fin m) :
      OrdinalRecursionSyntax.operator matrix ρ n h v = value (ρ 0) n h v := by
    simp only [OrdinalRecursionSyntax.operator, matrix, value_rename, Fin.lastCases_castSucc, Fin.lastCases_last]
}

derive_rename graph {m k} (w f d) with ρ using [OrdinalRecursionSyntax.recursor_rename, one_map]

derive_rename graphExists {m k} (w d) with ρ using
  [Formula.rename, graph_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.Internal.SyntaxRenameRecursionSyntax
