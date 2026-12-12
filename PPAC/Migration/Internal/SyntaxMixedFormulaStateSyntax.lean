import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxCodedMixedBinderFields


/-! 一般混合公式替换的实际七字段状态；合法性使用混合TermLists，源码仍作独立递归索引。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaStateSyntax
open Source SourceAlgebra SourceLogic SyntaxForestSyntax FormulaCodeSyntax
open SyntaxMixedImageCodeSyntax (termLists termLists_rename)

def seven {m} (r s a b c d q : Fin m) : Fin 7 → Fin m := Fin.cases r (Fin.cases s (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases q (Fin.elim0)))))))

def cell {m} (w r s a b c d q h : Fin m) : Formula m := forest 7 w (seven r s a b c d q) h

source_relation legal {m n} (w r s a b c d q : Fin m) via ρ :=
  ⟪termLists(w, a, b, c, d, r, s) ∧ formulaCode(w, q, c, d)⟫

use_formula_proofs StateSyntax.state []

derive_rename cell {m n} (w r s a b c d q h) with ρ using [forest_rename, seven_map]

derive_rename state {m n} (w r s a b c d q h) with ρ using [Formula.rename, cell_rename, legal_rename]

derive_rename existsState {m n} (w r s a b c d q) with ρ using
  [Formula.rename, state_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.Internal.SyntaxMixedFormulaStateSyntax
