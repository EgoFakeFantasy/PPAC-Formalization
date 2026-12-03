import PPAC.Migration.Internal.HornVariableExpr

/-! 原变量表达式与实际内部变量码的双向对应和等词传输。 -/
namespace PPAC.Migration.Internal.HornVariableValue
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

theorem code_output_subst {m} {Γ : Context m} (bound : Bool) (w idx y z : Fin m)
    (he : Derives Γ (.equal y z)) (hc : Derives Γ (SyntaxVariableSyntax.code bound w idx y)) :
    Derives Γ (SyntaxVariableSyntax.code bound w idx z) := by
  let P := SyntaxVariableSyntax.code bound w.castSucc idx.castSucc (Fin.last m)
  have h0 : P.instantiate y = SyntaxVariableSyntax.code bound w idx y := by simp only [P, Formula.instantiate, SyntaxVariableSyntax.code_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have h1 : P.instantiate z = SyntaxVariableSyntax.code bound w idx z := by simp only [P, Formula.instantiate, SyntaxVariableSyntax.code_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq h1 (Derives.eqSubst P he (of_eq h0.symm hc))

theorem graph_code {m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (e : Expr n)
    (w idx y : Fin m) (env : Fin n → Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env))
    (hi : Derives Γ (graph e w env idx)) (hy : Derives Γ (graph (HornVariableExpr.expression bound e) w env y)) :
    Derives Γ (SyntaxVariableSyntax.code bound w idx y) := by
  have he := SyntaxVariables.exists_code hZ bound w idx hw (HornExprRange.range hZ e w idx env hw hn hi)
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxVariableSyntax.code bound w.castSucc idx.castSucc (Fin.last m))
    from he in Δ : Γ
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename, hi => hi1 : graph_rename,
    hy => hy1 : graph_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hg := HornVariableExpr.code_graph bound e _ _ _ _ hi1 (.conjR hB)
  have heq := HornExprUnique.unique (ZFContext.under hZ B) (HornVariableExpr.expression bound e) _ _ _ _ hw1 hn1 hg hy1
  have ho := code_output_subst bound _ _ _ _ heq (.conjR hB)
  exact of_eq (SyntaxVariableSyntax.code_rename bound w idx y Fin.castSucc).symm ho

theorem code_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w idx y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxVariableSyntax.code bound w idx y)) : Derives Γ (.mem y w) :=
  SyntaxVariableDecode.range hZ bound w idx y hw hc

end PPAC.Migration.Internal.HornVariableValue
