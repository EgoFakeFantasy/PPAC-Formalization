import PPAC.Migration.Internal.OriginalArgumentValueInduction

/-! 任意真实候选运行由实际唯一输出纤维取得同一候选的完整Value。 -/
namespace PPAC.Migration.Internal.OriginalArgumentCandidateValue
open Source SourceAlgebra SourceLogic OriginalArgumentValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem output_subst {m} {Γ : Context m} (w mode depth parameter k c d n q v : Fin m)
    (he : Derives Γ (.equal q v)) (hv : Derives Γ (value w mode depth parameter k c d n q)) : Derives Γ (value w mode depth parameter k c d n v) := by
  subst_object he in hv at_matrix
    (raised_coords% value 1 (w mode depth parameter k c d n) (Fin.last m)) via [value_rename]

theorem at_run {m} {Γ : Context m} (w mode depth parameter k c d n q : Fin m)
    (hf : Derives Γ (fiber w mode depth parameter k c d n))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n q)) : Derives Γ (value w mode depth parameter k c d n q) := by
  obtain_object hV : V from hf in Δ : Γ
  have hr1 : Derives Δ (OriginalTransformRowSyntax.run 2 w.castSucc mode.castSucc depth.castSucc parameter.castSucc n.castSucc q.castSucc) := of_eq (OriginalTransformRowSyntax.run_rename 2 w mode depth parameter n q Fin.castSucc) (under hr V)
  have he := unique _ _ _ _ _ _ _ _ _ _ hV hr1
  exact of_eq (value_rename w mode depth parameter k c d n q Fin.castSucc).symm (output_subst _ _ _ _ _ _ _ _ _ _ (eq_symm he) hV)

end PPAC.Migration.Internal.OriginalArgumentCandidateValue
