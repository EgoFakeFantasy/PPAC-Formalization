import PPAC.Migration.Internal.LogicalAbstractAllQueries
import PPAC.Migration.Internal.LogicalHeadNormalization

/-! 原逻辑21嵌套数值头的完整构造子正规式；7个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule21Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 5 0 7 :=
  .bind ⟨21, [.arg 1, .arg 2]⟩ <|
  .bind ⟨7, [.arg 3, .arg 4]⟩ <|
  .bind ⟨9, [.prior 0]⟩ <|
  .bind ⟨9, [.arg 3]⟩ <|
  .bind ⟨9, [.arg 4]⟩ <|
  .bind ⟨7, [.prior 1, .prior 0]⟩ <|
  .bind ⟨7, [.prior 3, .prior 0]⟩ <|
  .root ⟨0, [.arg 0, .prior 6, .prior 0]⟩

def atValues {m} (w row : Fin m) (env : Fin 5 → Fin m) (ys : Fin 7 → Fin m) : Formula m :=
  program.matrix w row env ys

theorem atValues_rename {m l} (w row : Fin m) (env : Fin 5 → Fin m) (ys : Fin 7 → Fin m) (ρ : Fin m → Fin l) :
    (atValues w row env ys).rename ρ = atValues (ρ w) (ρ row) (fun i => ρ (env i)) (fun i => ρ (ys i)) :=
  program.matrix_rename w row env ys ρ

def body {m} (w row : Fin m) (env : Fin 5 → Fin m) : Formula (m+7) :=
  atValues (old 7 w) (old 7 row) (fun i => old 7 (env i)) (slot 7)

def normalized {m} (w row : Fin m) (env : Fin 5 → Fin m) : Formula m := existsMany 7 (body w row env)

theorem body_lift {m l} (w row : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) :
    (body w row env).rename (lift 7 ρ) = body (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.body_lift w row env ρ

theorem normalized_rename {m l} (w row : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) :
    (normalized w row env).rename ρ = normalized (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.normalized_rename w row env ρ

theorem intro_normalized {m} {Γ : Context m} (w row : Fin m) (env : Fin 5 → Fin m) (ys : Fin 7 → Fin m)
    (hc : Derives Γ (atValues w row env ys)) : Derives Γ (normalized w row env) :=
  program.intro_normalized w row env ys hc

theorem head_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 5 w env)) :
    Derives Γ ((graph ObjectLogicalAxiom.rule21.head w env row).iff (normalized w row env)) :=
  program.head_iff hZ w row env hw hn

end PPAC.Migration.Internal.LogicalRule21Head
