import PPAC.Migration.Internal.LogicalHeadNormalization

/-! 原逻辑26嵌套数值头的完整构造子正规式；2个中间码均在对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.LogicalRule26Head
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

private def program : LogicalHeadNormalization.Program 2 0 2 :=
  .bind ⟨26, [.arg 1]⟩ <|
  .bind ⟨3, [.arg 1, .arg 1]⟩ <|
  .root ⟨0, [.arg 0, .prior 1, .prior 0]⟩

def atValues {m} (w row : Fin m) (env : Fin 2 → Fin m) (ys : Fin 2 → Fin m) : Formula m :=
  program.matrix w row env ys

theorem atValues_rename {m l} (w row : Fin m) (env : Fin 2 → Fin m) (ys : Fin 2 → Fin m) (ρ : Fin m → Fin l) :
    (atValues w row env ys).rename ρ = atValues (ρ w) (ρ row) (fun i => ρ (env i)) (fun i => ρ (ys i)) :=
  program.matrix_rename w row env ys ρ

def body {m} (w row : Fin m) (env : Fin 2 → Fin m) : Formula (m+2) :=
  atValues (old 2 w) (old 2 row) (fun i => old 2 (env i)) (slot 2)

def normalized {m} (w row : Fin m) (env : Fin 2 → Fin m) : Formula m := existsMany 2 (body w row env)

theorem body_lift {m l} (w row : Fin m) (env : Fin 2 → Fin m) (ρ : Fin m → Fin l) :
    (body w row env).rename (lift 2 ρ) = body (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.body_lift w row env ρ

theorem normalized_rename {m l} (w row : Fin m) (env : Fin 2 → Fin m) (ρ : Fin m → Fin l) :
    (normalized w row env).rename ρ = normalized (ρ w) (ρ row) (fun i => ρ (env i)) :=
  program.normalized_rename w row env ρ

theorem intro_normalized {m} {Γ : Context m} (w row : Fin m) (env : Fin 2 → Fin m) (ys : Fin 2 → Fin m)
    (hc : Derives Γ (atValues w row env ys)) : Derives Γ (normalized w row env) :=
  program.intro_normalized w row env ys hc

theorem head_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 2 w env)) :
    Derives Γ ((graph ObjectLogicalAxiom.rule26.head w env row).iff (normalized w row env)) :=
  program.head_iff hZ w row env hw hn

end PPAC.Migration.Internal.LogicalRule26Head
