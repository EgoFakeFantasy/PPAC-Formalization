import PPAC.Migration.Internal.SyntaxRenameEvaluationExistence

/-! 实际后继域与完整图任意改变时，原重命名状态求值仍相同；全部候选输出在对象层比较。 -/
namespace PPAC.Migration.Internal.SyntaxRenameEvaluationUnique
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxRenameEvaluationSyntax
open SyntaxRenameRecursionSyntax
open SyntaxRenameRecursionSyntax (one one_map)
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs EvaluationUnique.graphs_agree {
  theorem graphs_agree {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w f g d t : Fin m)
      (hd : Derives Γ (ordinal d)) (ht : Derives Γ (ordinal t)) (hf : Derives Γ (graph w f d))
      (hg : Derives Γ (graph w g t)) : Derives Γ (GraphFamilySyntax.agrees f g) :=
    OrdinalRecursionCompatibility.compatible matrix (one w) f g d t
      (ZFContext.arithmetic hZ).base.extensionality (ZFContext.arithmetic hZ).base.foundation
      (ZFContext.separation hZ IterationSyntax.agreementMatrix.neg) (SyntaxRenameRecursionStep.deterministic hZ (one w)) hd ht hf hg

  theorem data_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n y u s f t g : Fin m)
      (hn : Derives Γ (ordinal n)) (hy : Derives Γ (data w s f n y)) (hu : Derives Γ (data w t g n u)) : Derives Γ (.equal y u) :=
    OrdinalEvaluation.data_unique matrix (one w) hZ (SyntaxRenameRecursionStep.deterministic hZ (one w))
      n y u s f t g hn hy hu

  theorem against_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n y u s f : Fin m)
      (hn : Derives Γ (ordinal n)) (hy : Derives Γ (data w s f n y)) (hu : Derives Γ (evaluation w n u)) : Derives Γ (.equal y u) :=
    OrdinalEvaluation.against_value matrix (one w) hZ (SyntaxRenameRecursionStep.deterministic hZ (one w))
      n y u s f hn hy hu

  theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n y u : Fin m)
      (hn : Derives Γ (ordinal n)) (hy : Derives Γ (evaluation w n y)) (hu : Derives Γ (evaluation w n u)) : Derives Γ (.equal y u) :=
    OrdinalEvaluation.unique matrix (one w) hZ (SyntaxRenameRecursionStep.deterministic hZ (one w))
      n y u hn hy hu
}

end PPAC.Migration.Internal.SyntaxRenameEvaluationUnique
