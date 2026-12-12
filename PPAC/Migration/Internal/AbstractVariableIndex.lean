import PPAC.Migration.Internal.HornVariableValue
import PPAC.Migration.Internal.HornExprExistence
import PPAC.Migration.Internal.OriginalAbstractTrace

/-! 从真实变量表达式图和实际变量码反向取出内部索引图；值见证只在对象EX中使用。 -/
namespace PPAC.Migration.Internal.AbstractVariableIndex
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

theorem code_index_subst {m} {Γ : Context m} (bound : Bool) (w i j y : Fin m)
    (he : Derives Γ (.equal i j)) (hc : Derives Γ (SyntaxVariableSyntax.code bound w i y)) :
    Derives Γ (SyntaxVariableSyntax.code bound w j y) := by
  subst_object he in hc at_matrix
    (SyntaxVariableSyntax.code bound w.castSucc (Fin.last m) y.castSucc) via [SyntaxVariableSyntax.code_rename]

family_theorem index_graph {m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (e : Expr n)
    (w idx x : Fin m) (env : Fin n → Fin m) ⟪omegaNaturalEnvironment [a => n]⟫
    (hg : Derives Γ (graph (HornVariableExpr.expression bound e) w env x))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx x)) : Derives Γ (graph e w env idx) := by
  with_zf hZ as hZ1 : obtain_object hB : B from (HornExprExistence.exists_value hZ e w env hw hn) in Δ : Γ
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename, hg => hg1 : graph_rename,
    hv => hv1 : SyntaxVariableSyntax.code_rename]
  have hc := HornVariableValue.graph_code hZ1 bound e _ _ _ _ hw1 hn1 (.conjR hB) hg1
  have he := SyntaxVariableDecode.index_eq hZ1 bound _ _ _ _ hw1 hc hv1
  have ho := output_subst e _ _ _ _ he (.conjR hB)
  exact of_eq (graph_rename e w idx env Fin.castSucc).symm ho

end PPAC.Migration.Internal.AbstractVariableIndex
