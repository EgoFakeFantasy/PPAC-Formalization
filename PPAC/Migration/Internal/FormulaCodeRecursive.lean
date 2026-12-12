import PPAC.Migration.Internal.FormulaCodeProperties

/-! 无额外载体前提的完整公式码递归双条件；根/上下文候选遍历所有内部集合。 -/
namespace PPAC.Migration.Internal.FormulaCodeRecursive
open Source SourceAlgebra SourceLogic OmegaSyntax PowerSetSyntax FormulaCodeSyntax FormulaCodeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_carrier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b f : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (carrier w a c)) :
    Derives Γ ((formulaCode w n b f).iff (criterion w n b f)) :=
  SyntaxTypeLocalTransfer.iff_trans (FormulaCodeCarrier.code_iff_typed hZ w a c n b f hc)
    (SyntaxTypeLocalTransfer.iff_trans (SyntaxTypeRecursive.recursive_iff hZ w a c n b f hw (.conjL hc) (.conjR hc))
      (FormulaCodeCriterionTransfer.criterion_iff hZ w a c n b f hc))

formula_proofs FormulaCodeRecursive.recursive_iff {
theorem recursive_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n b f : Fin m)
    (hw : Derives Γ (omega w)) :
    Derives Γ ((formulaCode w n b f).iff (criterion w n b f)) := by
  have he := FormulaCodeCarrier.exists_carrier hZ w
  let B := carrier w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply Derives.exE he
  apply Derives.exE (.hyp (Or.inl rfl))
  carry_facts Δ via (OrderedPairElimination.under_two · B) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hout := at_carrier (ZFContext.under_two hZ B) w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    n.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc hw2 hB
  have hh : Derives Δ (((formulaCode w n b f).iff (criterion w n b f)).raise.raise) := by
    simpa only [Formula.raise, Formula.iff, Formula.rename, formulaCode_rename, criterion_rename] using hout
  refine Derives.weaken ?_ hh
  rintro q (hq | ⟨s, hs, he⟩)
  · exact Or.inl hq
  · exact Or.inr ⟨s, Or.inr hs, he⟩
}
end PPAC.Migration.Internal.FormulaCodeRecursive
