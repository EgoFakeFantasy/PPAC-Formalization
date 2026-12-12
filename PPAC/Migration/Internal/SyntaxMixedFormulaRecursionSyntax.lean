import PPAC.Migration.Internal.SyntaxMixedFormulaOperatorMembership

/-! 完整混合替换状态集合值算子及原序数递归接口；固定参数只有内部ω。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaRecursionSyntax
open Source SourceAlgebra SourceLogic SyntaxMixedFormulaOperatorSyntax

use_formula_proofs RecursionSyntax.one []

derive_rename graph {m k} (w f d) with ρ using [OrdinalRecursionSyntax.recursor_rename, one_map]

derive_rename graphExists {m k} (w d) with ρ using
  [Formula.rename, graph_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.Internal.SyntaxMixedFormulaRecursionSyntax
