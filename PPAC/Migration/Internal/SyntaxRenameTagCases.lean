import PPAC.Migration.Internal.SyntaxRenameAtomicBase

/-! 原11个固定标签下的完整重命名分支精确筛选；内部码和字段不限制外部标准性。 -/
namespace PPAC.Migration.Internal.SyntaxRenameTagCases
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def tagBranch {m} (kind : Fin 11) (w R S r s a b c d n q : Fin m) : Formula m :=
  SyntaxRenameAtomicCases.branchForTag kind w R S r s a b c d n q

theorem filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) (arity : Nat)
    (w R S r s a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q)) : Derives Γ (tagBranch kind w R S r s a b c d n q) :=
  SyntaxRenameAtomicCases.filter_tag hZ kind arity w R S r s a b c d n q xs hw hc hr

theorem of_renamed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) (arity : Nat)
    (w R S r s a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hR : Derives Γ (SyntaxMapCodeSyntax.encoded w r a c R))
    (hS : Derives Γ (SyntaxMapCodeSyntax.encoded w s b d S))
    (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b c d n q)) :
    Derives Γ (tagBranch kind w R S r s a b c d n q) :=
  filter hZ kind arity w R S r s a b c d n q xs hw hc (SyntaxRenameActualGraphs.cases_of_renamed hZ w R S r s a b c d n q hw hR hS hr)
end PPAC.Migration.Internal.SyntaxRenameTagCases
