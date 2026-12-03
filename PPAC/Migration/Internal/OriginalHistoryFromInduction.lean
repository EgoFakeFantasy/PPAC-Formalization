import PPAC.Migration.Internal.OriginalFormulaInductionSyntax

/-! 由实际独立程序递归图和严格有类型子码的对象归纳假设，实际构造历史比较与内部历史见证。 -/
namespace PPAC.Migration.Internal.OriginalHistoryFromInduction
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem from_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter h R S a b c d n : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))
    (hi : Derives Γ (OriginalFormulaInductionSyntax.prefixIH w mode depth parameter R S a b c d n)) :
    Derives Γ (OriginalFormulaHistoryAgreementSyntax.agreement w mode depth parameter h R S a b c d n) := by
  assume_object [2] G : (Formula.mem (slot 2 0) (old 2 n)).conj (FormulaCodeSyntax.formulaCode (old 2 w) (slot 2 0) (old 2 a) (old 2 b))
    in_context Δ := (raisedContext 2 Γ)
  have hZ1 : ZFContext.Evidence Δ := HornBinderRules.zf_body 2 hZ G
  move_facts (HornBinderRules.under_body 2 · G) with [hw => hw1, hn => hn1 : OrdinalSyntax.ordinal_rename,
    hg => hg1 : FormulaTransformRecursionSyntax.graph_rename, hi => hi1]
  have hG : Derives Δ G := .hyp (Or.inl rfl)
  have hRun := OriginalFormulaInductionSyntax.prefixIH_at (old 2 w) (old 2 mode) (old 2 depth) (old 2 parameter) (old 2 R) (old 2 S) (old 2 a) (old 2 b) (old 2 c) (old 2 d) (old 2 n) (slot 2 0) (slot 2 1) hi1 (.conjL hG) (.conjR hG)
  have hRead := OriginalHistoryRead.read_iff_executed hZ1 (old 2 w) (old 2 h) (old 2 n) (slot 2 0) (old 2 R) (old 2 S) (old 2 a) (old 2 b) (old 2 c) (old 2 d) (slot 2 1) hw1 hn1 (.conjL hG) hg1
  exact SyntaxTypeLocalTransfer.iff_trans hRun (.conjI (.conjR hRead) (.conjL hRead))

end PPAC.Migration.Internal.OriginalHistoryFromInduction
