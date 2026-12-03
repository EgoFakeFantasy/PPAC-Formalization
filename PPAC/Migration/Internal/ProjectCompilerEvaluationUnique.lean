import PPAC.Migration.Internal.ProjectCompilerEvaluationExistence

/-! Uniqueness of compiler evaluation across recursion graphs on the same input. -/
namespace PPAC.Migration.Internal.ProjectCompilerEvaluationUnique
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax ProjectCompilerEvaluationSyntax
open ProjectCompilerRecursionSyntax
open SyntaxAtomSyntax (two two_map)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem graphs_agree {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c f g d t : Fin m)
    (hd : Derives Γ (ordinal d)) (ht : Derives Γ (ordinal t)) (hf : Derives Γ (graph w c f d))
    (hg : Derives Γ (graph w c g t)) : Derives Γ (GraphFamilySyntax.agrees f g) :=
  OrdinalRecursionCompatibility.compatible matrix (two w c) f g d t
    (ZFContext.arithmetic hZ).base.extensionality (ZFContext.arithmetic hZ).base.foundation
    (ZFContext.separation hZ IterationSyntax.agreementMatrix.neg) (ProjectCompilerRecursionStep.deterministic hZ (two w c)) hd ht hf hg

theorem data_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n y u s f t g : Fin m)
    (hn : Derives Γ (ordinal n)) (hy : Derives Γ (data w c s f n y)) (hu : Derives Γ (data w c t g n u)) : Derives Γ (.equal y u) :=
  OrdinalEvaluation.data_unique matrix (SyntaxAtomSyntax.two w c) hZ (ProjectCompilerRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    n y u s f t g hn hy hu

private theorem evaluation_eq {m} (w c n y : Fin m) :
    evaluation w c n y = OrdinalEvaluation.evaluation matrix (SyntaxAtomSyntax.two w c) n y := by
  have up {l} (x z : Fin l) : ReplacementPredicates.paramsUp (SyntaxAtomSyntax.two x z) =
      SyntaxAtomSyntax.two x.castSucc z.castSucc := SyntaxAtomSyntax.two_map x z Fin.castSucc
  simp only [OrdinalEvaluation.evaluation, OrdinalEvaluation.data, evaluation, data, graph, up]

theorem against_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n y u s f : Fin m)
    (hn : Derives Γ (ordinal n)) (hy : Derives Γ (data w c s f n y)) (hu : Derives Γ (evaluation w c n u)) : Derives Γ (.equal y u) := by
  rw [evaluation_eq] at hu
  exact OrdinalEvaluation.against_value matrix (SyntaxAtomSyntax.two w c) hZ (ProjectCompilerRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    n y u s f hn hy hu

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n y u : Fin m)
    (hn : Derives Γ (ordinal n)) (hy : Derives Γ (evaluation w c n y)) (hu : Derives Γ (evaluation w c n u)) : Derives Γ (.equal y u) := by
  rw [evaluation_eq] at hy hu
  exact OrdinalEvaluation.unique matrix (SyntaxAtomSyntax.two w c) hZ (ProjectCompilerRecursionStep.deterministic hZ (SyntaxAtomSyntax.two w c))
    n y u hn hy hu

end PPAC.Migration.Internal.ProjectCompilerEvaluationUnique
