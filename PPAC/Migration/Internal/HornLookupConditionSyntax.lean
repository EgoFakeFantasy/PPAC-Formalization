import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.HornLookupTraceClosed

/-! 完整原规则表关系式编译的任意内部ω子集轨迹条件；不限定为宿主有限轨迹。 -/
namespace PPAC.Migration.Internal.HornLookupConditionSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornLookupSoundSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation witness {m k} (w r R : Fin m) via ρ := ⟪RestrictionSyntax.subset(R, w) ∧ r ∈ R ∧ closed(w, R)⟫
  using [RestrictionSyntax.subset_rename, HornLookupSoundSyntax.closed_rename]

source_relation condition {m k} (w r : Fin m) via ρ := ⟪∃ x, witness(w, r, x)⟫

theorem intro_condition {m} {Γ : Context m} (w r R : Fin m) (hw : Derives Γ (witness w r R)) : Derives Γ (condition w r) := by
  apply Derives.exI R
  exact of_eq (by simp only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hw

end PPAC.Migration.Internal.HornLookupConditionSyntax
