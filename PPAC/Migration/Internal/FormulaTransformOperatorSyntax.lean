import PPAC.Migration.Internal.FormulaTransformStepCorrectness

/-! 独立编译公式程序的状态集合算子；原Separation构造实际内部集合值。 -/
namespace PPAC.Migration.Internal.FormulaTransformOperatorSyntax
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax FormulaTransformProgramSyntax SyntaxMixedFormulaQuerySyntax

def rowBody {m} (w n h p : Fin m) : Formula (m+7) :=
  (SyntaxMixedFormulaStateSyntax.state w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc.castSucc (Fin.last (m+5)).castSucc (Fin.last (m+6)) p.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc).conj
    (step w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc.castSucc (Fin.last (m+5)).castSucc h.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+6)))

source_relation row {m k} (w n h p : Fin m) via ρ := .ex (.ex (.ex (.ex (.ex (.ex (.ex (rowBody w n h p)))))))
  naturality_by simp only [row, rowBody, Formula.rename, SyntaxMixedFormulaStateSyntax.state_rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def selectionMatrix : Formula (3+1) := row (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)

source_relation value {m k} (w n h v : Fin m) via ρ := MinimalPredicates.separated selectionMatrix (three w n h) w v
  naturality_by simp only [value, MinimalPredicates.separated_rename, three_map]

theorem selection_at {m} (ρ : Fin 3 → Fin m) (p : Fin m) :
    MinimalPredicates.pred selectionMatrix ρ p = row (ρ 0) (ρ 1) (ρ 2) p := by
  simp only [MinimalPredicates.pred, selectionMatrix, row_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

end PPAC.Migration.Internal.FormulaTransformOperatorSyntax
