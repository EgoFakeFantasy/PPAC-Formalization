import PPAC.Migration.Internal.SyntaxMixedFormulaAtomOutput

/-! 假/真空原子的实际自替换与全内部候选唯一性。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaNullary
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedFormulaJudgmentSyntax
open SyntaxMixedFormulaOutputSyntax SyntaxNodeSyntax SyntaxAtomSyntax SyntaxRenameBinders
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem intro_self {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool) (w r s a b c d n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w r s a b c d n))
    (hc : Derives Γ (constructor 0 (nullaryTag truth) w Fin.elim0 n)) :
    Derives Γ (substituted w r s a b c d n n) := by
  have hr := Derives.conjL (.conjR hi)
  have hs := Derives.conjR (.conjR hi)
  have hctx : Derives Γ (SyntaxTermSyntax.contexts w c d) := .conjL (.conjR hr)
  have hsrc : Derives Γ (SyntaxTermSyntax.contexts w a b) := .conjI (.conjL hr) (.conjL hs)
  have ht := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ truth w c d n hw hc)) hctx
  have hA : Derives Γ (SyntaxMixedFormulaAtomSyntax.nullary truth w a b c d n n) :=
    .conjI (.conjI hsrc hc) (.conjI hctx hc)
  have hl : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w r s a b c d n n) := by
    cases truth
    · exact .disjL (.disjL hA)
    · exact .disjL (.disjR hA)
  exact SyntaxMixedFormulaCases.intro_from_cases hZ w r s a b c d n n hw hi ht hl

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool) (w r s a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor 0 (nullaryTag truth) w Fin.elim0 n))
    (hr : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (.equal q n) := by
  have hA : Derives Γ (SyntaxMixedFormulaAtomSyntax.nullary truth w a b c d n q) := by
    cases truth
    · exact SyntaxMixedFormulaCases.atomic_of_substituted hZ 0 0 w r s a b c d n q Fin.elim0 hw hc hr
    · exact SyntaxMixedFormulaCases.atomic_of_substituted hZ 1 0 w r s a b c d n q Fin.elim0 hw hc hr
  exact SyntaxConstructors.unique hZ 0 (nullaryTag truth) w Fin.elim0 q n hw (.conjR (.conjR hA)) hc

use_formula_proofs Nullary.actual_fiber []
end PPAC.Migration.Internal.SyntaxMixedFormulaNullary
