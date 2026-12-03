import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.SyntaxMixedFormulaRecursionStep

/-! 全11类具体混合替换状态算子的原递归图实际存在唯一；原幂集提供真实集合值载体。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaRecursors
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic SyntaxMixedFormulaRecursionSyntax SyntaxMixedFormulaQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem all_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) : Derives Γ (recursors w) :=
  OrdinalEvaluation.all_unique matrix (one w) hZ
    (SyntaxMixedFormulaRecursionStep.total hZ (one w)) (SyntaxMixedFormulaRecursionStep.deterministic hZ (one w))

theorem at_ordinal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (OrdinalRecursionExistenceSyntax.fiber matrix (one w) d) :=
  OrdinalEvaluation.at_ordinal matrix (one w) d (all_unique hZ w) hd

theorem exists_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (graphExists w d) :=
  OrdinalEvaluation.exists_graph matrix (one w) d (at_ordinal hZ w d hd)

end PPAC.Migration.Internal.SyntaxMixedFormulaRecursors
