import PPAC.Migration.Internal.SyntaxMixedFormulaLocalSyntax

/-! 原ω上的混合替换状态Separation；七字段实际元数据与完整11类局部混合替换判据。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOperatorSyntax
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxMixedFormulaLocalSyntax SyntaxMixedFormulaQuerySyntax

use_formula_proofs OperatorSyntax.rowBody [SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax]

derive_rename row {m k} (w n h p) with ρ using
  [rowBody, Formula.rename, SyntaxMixedFormulaStateSyntax.state_rename, content_rename, Formula.liftRen,
   Fin.lastCases_last, Fin.lastCases_castSucc]

theorem selection_at {m} (ρ : Fin 3 → Fin m) (p : Fin m) :
    MinimalPredicates.pred selectionMatrix ρ p = row (ρ 0) (ρ 1) (ρ 2) p := by
  simp only [MinimalPredicates.pred, selectionMatrix, row_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename value {m k} (w n h v) with ρ using [MinimalPredicates.separated_rename, three_map]

use_formula_proofs OperatorSyntax.value_at [SyntaxRenameStateSyntax => SyntaxMixedFormulaStateSyntax,
    SyntaxRenameStateSyntax.eliminate_seven => SyntaxRenameStateSyntax.eliminate_seven]
end PPAC.Migration.Internal.SyntaxMixedFormulaOperatorSyntax
