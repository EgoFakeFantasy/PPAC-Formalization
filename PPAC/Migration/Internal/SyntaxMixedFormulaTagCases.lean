import PPAC.Migration.Internal.SyntaxMixedFormulaCases

/-! 原11个固定标签下的完整混合替换分支精确筛选；内部码和字段不限制外部标准性。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaTagCases
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def tagBranch {m} (kind : Fin 11) (w R S a b c d n q : Fin m) : Formula m :=
  SyntaxMixedFormulaAtomicCases.branchForTag kind w R S a b c d n q

theorem filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) (arity : Nat)
    (w R S a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w R S a b c d n q)) : Derives Γ (tagBranch kind w R S a b c d n q) :=
  SyntaxMixedFormulaAtomicCases.filter_tag hZ kind arity w R S a b c d n q xs hw hc hr

theorem of_substituted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) (arity : Nat)
    (w R S a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w))
    (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q)) :
    Derives Γ (tagBranch kind w R S a b c d n q) :=
  filter hZ kind arity w R S a b c d n q xs hw hc (SyntaxMixedFormulaCases.cases_of_substituted hZ w R S a b c d n q hw hr)
end PPAC.Migration.Internal.SyntaxMixedFormulaTagCases
