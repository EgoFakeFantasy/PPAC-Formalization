import PPAC.Migration.Internal.LogicalHeadContracts
import PPAC.Migration.Internal.ProofForallBounds
import PPAC.Migration.Internal.HornExprExistence

/-! 原forall头的实际嵌套node3[v0,node9[v1],v2]，中间全称公式码由对象EX取得／消去。 -/
namespace PPAC.Migration.Internal.ProofForallHead
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)

def quantified : Expr 4 := ObjectProofNode.node 9 [.var 1]

def fields {m} (env : Fin 4 → Fin m) (v : Fin m) : Fin 3 → Fin m :=
  Fin.cases (env 0) (Fin.cases v (Fin.cases (env 2) Fin.elim0))

theorem fields_map {m l} (env : Fin 4 → Fin m) (v : Fin m) (ρ : Fin m → Fin l) :
    (fun i => ρ (fields env v i)) = fields (fun j => ρ (env j)) (ρ v) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun t => Fin.elim0 t) k) j) i

source_relation atQuantifier {m l} (w row v : Fin m) (env : Fin 4 → Fin m) via ρ :=
  (SyntaxNodeSyntax.constructor 1 9 w (fun _ : Fin 1 => env 1) v).conj
    (SyntaxNodeSyntax.constructor 3 3 w (fields env v) row)
  naturality_by simp only [atQuantifier, Formula.rename, SyntaxNodeSyntax.constructor_rename, fields_map]

source_relation normalized {m l} (w row : Fin m) (env : Fin 4 → Fin m) via ρ := .ex
  (atQuantifier w.castSucc row.castSucc (Fin.last m) (fun j => (env j).castSucc))
  naturality_by simp only [normalized, Formula.rename, atQuantifier_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_normalized {m} {Γ : Context m} (w row v : Fin m) (env : Fin 4 → Fin m)
    (h : Derives Γ (atQuantifier w row v env)) : Derives Γ (normalized w row env) := by
  apply Derives.exI v
  simpa only [normalized, Formula.instantiate, atQuantifier_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h

theorem quantified_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env)) :
    Derives Γ ((graph quantified w env v).iff (SyntaxNodeSyntax.constructor 1 9 w (fun _ : Fin 1 => env 1) v)) :=
  (logical_head_program% quantified : LogicalHeadNormalization.Program 4 0 0).head_iff hZ w v env hw hn

theorem outer_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row v : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hv : Derives Γ (graph quantified w env v)) :
    Derives Γ ((graph ObjectProofNode.forallShape.head w env row).iff
      (SyntaxNodeSyntax.constructor 3 3 w (fields env v) row)) :=
  HornExprConstructor.ternary hZ hw hn (.conjI (environmentNat_at w env hn 0) (.eqRefl _)) hv
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

theorem head_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env)) :
    Derives Γ ((graph ObjectProofNode.forallShape.head w env row).iff (normalized w row env)) :=
  (logical_head_program% ObjectProofNode.forallShape.head : LogicalHeadNormalization.Program 4 0 1).head_iff hZ w row env hw hn

end PPAC.Migration.Internal.ProofForallHead
