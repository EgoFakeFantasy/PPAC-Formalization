import PPAC.Migration.Internal.OrdinalEvaluation
import PPAC.Migration.Internal.ProjectCompilerRecursionStep

/-! Existence and uniqueness of the compiler recursion graph on each internal ordinal. -/
namespace PPAC.Migration.Internal.ProjectCompilerRecursors
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax ProjectCompilerRecursionSyntax SyntaxContextCarrierSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem all_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c : Fin m) : Derives Γ (recursors w c) :=
  OrdinalEvaluation.all_unique matrix (two w c) hZ
    (ProjectCompilerRecursionStep.total hZ (two w c)) (ProjectCompilerRecursionStep.deterministic hZ (two w c))

theorem at_ordinal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (OrdinalRecursionExistenceSyntax.fiber matrix (two w c) d) :=
  OrdinalEvaluation.at_ordinal matrix (two w c) d (all_unique hZ w c) hd

theorem exists_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c d : Fin m)
    (hd : Derives Γ (OrdinalSyntax.ordinal d)) : Derives Γ (graphExists w c d) := by
  have up : ReplacementPredicates.paramsUp (two w c) = two w.castSucc c.castSucc := SyntaxAtomSyntax.two_map w c Fin.castSucc
  simpa only [OrdinalRecursionSyntax.recursorExists, up, graphExists, graph] using
    OrdinalEvaluation.exists_graph matrix (two w c) d (at_ordinal hZ w c d hd)

end PPAC.Migration.Internal.ProjectCompilerRecursors
