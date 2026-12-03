import PPAC.Migration.Internal.LogicalInstantiateAllQueries
import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑23嵌套数值头的完整构造子正规式；3个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule23Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 4 0 3 :=
  .bind ⟨23, [.arg 1, .arg 2]⟩ <|
  .bind ⟨10, [.arg 1]⟩ <|
  .bind ⟨7, [.arg 3, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 2, .prior 0]⟩

def part1 : Expr 4 := ObjectLogicalAxiom.node 10 [.var 1]

def fields1 {m} (env : Fin 4 → Fin m) : Fin 1 → Fin m := (Fin.cases (env 1) (Fin.elim0))

theorem node1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    : Derives Γ ((graph part1 w env v).iff (SyntaxNodeSyntax.constructor 1 10 w (fields1 env) v)) := by
  exact HornExprConstructor.unary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))

def part2 : Expr 4 := ObjectLogicalAxiom.node 7 [.var 3, part1]

def fields2 {m} (env : Fin 4 → Fin m) (c1 : Fin m) : Fin 2 → Fin m := (Fin.cases (env 3) (Fin.cases (c1) (Fin.elim0)))

theorem node2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c1 : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hc1 : Derives Γ (graph part1 w env c1))
    : Derives Γ ((graph part2 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields2 env c1) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 3) (.eqRefl _))
    hc1

derive_logical_head program for ObjectLogicalAxiom.rule23.head arity 4 witnesses 3

end PPAC.Migration.Internal.LogicalRule23Head
