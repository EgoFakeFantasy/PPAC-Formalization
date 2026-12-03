import PPAC.Migration.Internal.LogicalAbstractAllQueries
import PPAC.Migration.Internal.LogicalHeadNormalization

/-! 原逻辑24嵌套数值头的完整构造子正规式；6个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule24Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 4 0 6 :=
  .bind ⟨24, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 3, .arg 2]⟩ <|
  .bind ⟨9, [.prior 0]⟩ <|
  .bind ⟨10, [.arg 3]⟩ <|
  .bind ⟨7, [.prior 0, .arg 2]⟩ <|
  .bind ⟨7, [.prior 2, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 5, .prior 0]⟩

def part1 : Expr 4 := ObjectLogicalAxiom.node 7 [.var 3, .var 2]

def fields1 {m} (env : Fin 4 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 3) (Fin.cases (env 2) (Fin.elim0)))

theorem node1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    : Derives Γ ((graph part1 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields1 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 3) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part2 : Expr 4 := ObjectLogicalAxiom.node 9 [part1]

def fields2 {m} (_env : Fin 4 → Fin m) (c1 : Fin m) : Fin 1 → Fin m := (Fin.cases (c1) (Fin.elim0))

theorem node2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c1 : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hc1 : Derives Γ (graph part1 w env c1))
    : Derives Γ ((graph part2 w env v).iff (SyntaxNodeSyntax.constructor 1 9 w (fields2 env c1) v)) := by
  exact HornExprConstructor.unary hZ hw hn hc1

def part3 : Expr 4 := ObjectLogicalAxiom.node 10 [.var 3]

def fields3 {m} (env : Fin 4 → Fin m) : Fin 1 → Fin m := (Fin.cases (env 3) (Fin.elim0))

theorem node3_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    : Derives Γ ((graph part3 w env v).iff (SyntaxNodeSyntax.constructor 1 10 w (fields3 env) v)) := by
  exact HornExprConstructor.unary hZ hw hn (.conjI (environmentNat_at w env hn 3) (.eqRefl _))

def part4 : Expr 4 := ObjectLogicalAxiom.node 7 [part3, .var 2]

def fields4 {m} (env : Fin 4 → Fin m) (c3 : Fin m) : Fin 2 → Fin m := (Fin.cases (c3) (Fin.cases (env 2) (Fin.elim0)))

theorem node4_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c3 : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hc3 : Derives Γ (graph part3 w env c3))
    : Derives Γ ((graph part4 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields4 env c3) v)) := by
  exact HornExprConstructor.binary hZ hw hn hc3
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part5 : Expr 4 := ObjectLogicalAxiom.node 7 [part2, part4]

def fields5 {m} (_env : Fin 4 → Fin m) (c2 c4 : Fin m) : Fin 2 → Fin m := (Fin.cases (c2) (Fin.cases (c4) (Fin.elim0)))

theorem node5_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c2 c4 : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hc2 : Derives Γ (graph part2 w env c2))
    (hc4 : Derives Γ (graph part4 w env c4))
    : Derives Γ ((graph part5 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields5 env c2 c4) v)) := by
  exact HornExprConstructor.binary hZ hw hn hc2 hc4

def atValues {m} (w row : Fin m) (env : Fin 4 → Fin m) (ys : Fin 6 → Fin m) : Formula m :=
  program.matrix w row env ys

theorem atValues_rename {m l} (w row : Fin m) (env : Fin 4 → Fin m) (ys : Fin 6 → Fin m) (ρ : Fin m → Fin l) :
    (atValues w row env ys).rename ρ = atValues (ρ w) (ρ row) (fun i => ρ (env i)) (fun i => ρ (ys i)) :=
  program.matrix_rename w row env ys ρ

def body {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula (m+6) :=
  atValues (old 6 w) (old 6 row) (fun i => old 6 (env i)) (slot 6)

def normalized {m} (w row : Fin m) (env : Fin 4 → Fin m) : Formula m := existsMany 6 (body w row env)

theorem body_lift {m l} (w row : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) :
    (body w row env).rename (lift 6 ρ) = body (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.body_lift w row env ρ

theorem normalized_rename {m l} (w row : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) :
    (normalized w row env).rename ρ = normalized (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.normalized_rename w row env ρ

theorem intro_normalized {m} {Γ : Context m} (w row : Fin m) (env : Fin 4 → Fin m) (ys : Fin 6 → Fin m)
    (hc : Derives Γ (atValues w row env ys)) : Derives Γ (normalized w row env) :=
  program.intro_normalized w row env ys hc

theorem head_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env)) :
    Derives Γ ((graph ObjectLogicalAxiom.rule24.head w env row).iff (normalized w row env)) :=
  program.head_iff hZ w row env hw hn

end PPAC.Migration.Internal.LogicalRule24Head
