import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.SyntaxTypeRecursionStep

/-! 具体上下文集合值算子的原递归图实际存在唯一，连同实际三层载体；不依赖宿主递归。 -/
namespace PPAC.Migration.Internal.SyntaxTypeRecursors
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxTypeRecursionSyntax SyntaxContextCarrierSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs SyntaxTypeRecursors.typed_recursors {
theorem all_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c : Fin m) : Derives Γ (recursors w c) :=
  OrdinalEvaluation.all_unique matrix (two w c) hZ
    (SyntaxTypeRecursionStep.total hZ (two w c)) (SyntaxTypeRecursionStep.deterministic hZ (two w c))

theorem at_ordinal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (OrdinalRecursionExistenceSyntax.fiber matrix (two w c) d) :=
  OrdinalEvaluation.at_ordinal matrix (two w c) d (all_unique hZ w c) hd

theorem exists_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (graphExists w c d) := by
  have up : ReplacementPredicates.paramsUp (two w c) = two w.castSucc c.castSucc := SyntaxAtomSyntax.two_map w c Fin.castSucc
  simpa only [OrdinalRecursionSyntax.recursorExists, up, graphExists, graph] using
    OrdinalEvaluation.exists_graph matrix (two w c) d (at_ordinal hZ w c d hd)
}

end PPAC.Migration.Internal.SyntaxTypeRecursors
