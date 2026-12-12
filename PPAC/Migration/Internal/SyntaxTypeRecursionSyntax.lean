import PPAC.Migration.Internal.SyntaxTypeStateMembership

/-! 完整类型上下文集合值算子和原超限递归图AST；末三槽为真实索引、前段图、输出状态。 -/
namespace PPAC.Migration.Internal.SyntaxTypeRecursionSyntax
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxTypeStateSyntax SyntaxContextCarrierSyntax

formula_proofs SyntaxTypeRecursionSyntax.graph_formulas {
def matrix : Formula (2+3) :=
  state (0 : Fin 2).castSucc.castSucc.castSucc (1 : Fin 2).castSucc.castSucc.castSucc
    (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4)
def recursors {m} (w c : Fin m) : Formula m := OrdinalRecursionExistenceSyntax.allUnique matrix (two w c)
def graph {m} (w c f d : Fin m) : Formula m := OrdinalRecursionSyntax.recursor matrix (two w c) f d
def graphExists {m} (w c d : Fin m) : Formula m := .ex
  (graph w.castSucc c.castSucc (Fin.last m) d.castSucc)

theorem matrix_operator {m} (ρ : Fin 2 → Fin m) (n h v : Fin m) :
    OrdinalRecursionSyntax.operator matrix ρ n h v = state (ρ 0) (ρ 1) n h v := by
  simp only [OrdinalRecursionSyntax.operator, matrix, state_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename graph {m k} (w c f d) with r using [OrdinalRecursionSyntax.recursor_rename, two_map]

derive_rename graphExists {m k} (w c d) with r using
  [Formula.rename, graph_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
}

end PPAC.Migration.Internal.SyntaxTypeRecursionSyntax
