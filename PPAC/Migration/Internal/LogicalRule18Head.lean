import PPAC.Migration.Internal.LogicalHeadContracts

/-! 原逻辑18嵌套数值头的完整构造子正规式；4个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule18Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 3 0 4 :=
  .bind ⟨18, [.arg 1, .arg 2]⟩ <|
  .bind ⟨8, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.prior 1, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 3, .prior 0]⟩

def part1 : Expr 3 := ObjectLogicalAxiom.node 8 [.var 1, .var 2]

def fields1 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 1) (Fin.cases (env 2) (Fin.elim0)))

theorem node1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part1 w env v).iff (SyntaxNodeSyntax.constructor 2 8 w (fields1 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part2 : Expr 3 := ObjectLogicalAxiom.node 7 [.var 1, .var 2]

def fields2 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 1) (Fin.cases (env 2) (Fin.elim0)))

theorem node2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part2 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields2 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part3 : Expr 3 := ObjectLogicalAxiom.node 7 [part1, part2]

def fields3 {m} (_env : Fin 3 → Fin m) (c1 c2 : Fin m) : Fin 2 → Fin m := (Fin.cases (c1) (Fin.cases (c2) (Fin.elim0)))

theorem node3_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c1 c2 : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hc1 : Derives Γ (graph part1 w env c1))
    (hc2 : Derives Γ (graph part2 w env c2))
    : Derives Γ ((graph part3 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields3 env c1 c2) v)) := by
  exact HornExprConstructor.binary hZ hw hn hc1 hc2

derive_logical_head program for ObjectLogicalAxiom.rule18.head arity 3 witnesses 4

end PPAC.Migration.Internal.LogicalRule18Head
