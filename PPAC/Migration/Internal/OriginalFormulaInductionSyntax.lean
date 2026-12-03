import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.OriginalHistoryRead

/-! 严格有类型子码的对象执行归纳假设，以及实际历史和完整比较公式的内部存在包。 -/
namespace PPAC.Migration.Internal.OriginalFormulaInductionSyntax
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

source_relation prefixIH {m j} (w mode depth parameter R S a b c d n : Fin m) via ρ :=
  ⟪∀ u u1, u ∈ n ∧ FormulaCodeSyntax.formulaCode(w, u, a, b)
    → (OriginalTransformRowSyntax.run(3, w, mode, depth, parameter, u, u1)
    ↔ FormulaTransformExecutionSyntax.executed(w, R, S, a, b, c, d, u, u1))⟫

theorem prefixIH_at {m} {Γ : Context m} (w mode depth parameter R S a b c d n x X : Fin m)
    (hi : Derives Γ (prefixIH w mode depth parameter R S a b c d n))
    (hx : Derives Γ (.mem x n)) (ht : Derives Γ (FormulaCodeSyntax.formulaCode w x a b)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter x X).iff (FormulaTransformExecutionSyntax.executed w R S a b c d x X)) := by
  have hh := Derives.allE X (Derives.allE x hi)
  have he : Derives Γ (((Formula.mem x n).conj (FormulaCodeSyntax.formulaCode w x a b)).imp ((OriginalTransformRowSyntax.run 3 w mode depth parameter x X).iff (FormulaTransformExecutionSyntax.executed w R S a b c d x X))) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, Formula.iff, FormulaCodeSyntax.formulaCode_rename, OriginalTransformRowSyntax.run_rename, FormulaTransformExecutionSyntax.executed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh
  exact .impE he (.conjI hx ht)

end PPAC.Migration.Internal.OriginalFormulaInductionSyntax
