import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.TermTransformProgramCorrectness

/-! 受检程序的实际结果及比较全部内部候选的唯一纤维。 -/
namespace PPAC.Migration.Internal.TermTransformProgramValueSyntax
open Source SourceAlgebra SourceLogic TermTransformProgramSyntax

source_relation uniqueOutput {m k} (w R S a b c d n q : Fin m) via ρ :=
  ⟪∀ u, checked(w, R, S, a, b, c, d, n, u) → u = q⟫

source_relation value {m k} (w R S a b c d n q : Fin m) via ρ :=
  ⟪checked(w, R, S, a, b, c, d, n, q) ∧ SyntaxTermSyntax.term(w, c, d, q) ∧ q ∈ w
    ∧ uniqueOutput(w, R, S, a, b, c, d, n, q)⟫

source_relation fiber {m k} (w R S a b c d n : Fin m) via ρ := ⟪∃ x, value(w, R, S, a, b, c, d, n, x)⟫

theorem intro_fiber {m} {Γ : Context m} (w R S a b c d n q : Fin m) (hq : Derives Γ (value w R S a b c d n q)) :
    Derives Γ (fiber w R S a b c d n) := by
  apply Derives.exI q
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, value_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq

end PPAC.Migration.Internal.TermTransformProgramValueSyntax
