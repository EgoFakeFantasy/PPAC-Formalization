import PPAC.Migration.Internal.LogicalHeadContracts
import PPAC.Migration.Internal.ProofLogicalSyntax

/-! 逻辑证明节点的两个实际三字段头、查询行码EX和全部赋值界。 -/
namespace PPAC.Migration.Internal.ProofLogicalQueries
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax ProofLogicalSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)

theorem head_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env)) :
    Derives Γ ((graph ObjectProofNode.logicalShape.head w env row).iff (SyntaxNodeSyntax.constructor 3 0 w (headFields env) row)) :=
  (logical_head_program% ObjectProofNode.logicalShape.head : LogicalHeadNormalization.Program 3 0 0).head_iff hZ w row env hw hn

theorem query_constructor_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env)) :
    Derives Γ ((bundle w env).iff (OriginalLogicalExprQuery.rowQuery 3 0 w (queryFields env))) :=
  (logical_head_program% queryExpr : LogicalHeadNormalization.Program 3 0 0).query_iff hZ w env
    (LogicalOriginalNodeSyntax.table w.castSucc (Fin.last m)) hw hn

theorem query_normalized_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env)) (hz : Derives Γ (empty z)) :
    Derives Γ ((bundle w env).iff (specification w z env)) := by
  apply SyntaxTypeLocalTransfer.iff_trans (query_constructor_iff hZ w env hw hn)
  apply FormulaCodeCongruence.ex_congr
  apply FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl _)
  have hw1 := of_eq (omega_rename w Fin.castSucc) (HornBinderRules.under_many 1 hw)
  have hz1 := of_eq (empty_rename z Fin.castSucc) (HornBinderRules.under_many 1 hz)
  exact LogicalOriginalNodes.table_iff (HornBinderRules.zf_many 1 hZ) w.castSucc z.castSucc (Fin.last m) hw1 hz1

theorem all_assignment_bounds {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hh : Derives Γ (graph ObjectProofNode.logicalShape.head w env row)) : Derives Γ (HornExprBounds.environmentBound 3 row env) := by
  have hVars : ∀ i, i ∈ ObjectProofNode.logicalShape.head.variables := by decide
  exact HornExprBounds.intro_environmentBound row env (fun i => HornExprBounds.variable_bound hZ ObjectProofNode.logicalShape.head i (hVars i) w row env hw hn hh)

end PPAC.Migration.Internal.ProofLogicalQueries
