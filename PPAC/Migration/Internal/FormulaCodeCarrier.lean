import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.FormulaCodeTransport

/-! 实际二层幂集载体存在唯一；FormulaCode与任意真实载体上的Typed精确等价。 -/
namespace PPAC.Migration.Internal.FormulaCodeCarrier
open Source SourceAlgebra SourceLogic PowerSetSyntax SyntaxTypeJudgmentSyntax FormulaCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs FormulaCodeCarrier.unique {
theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c d t : Fin m)
    (hc : Derives Γ (carrier w a c)) (ht : Derives Γ (carrier w d t)) :
    Derives Γ ((Formula.equal a d).conj (.equal c t)) := by
  have he := (ZFContext.arithmetic hZ).base.extensionality
  have ha := PowerSetLogic.unique a d w he (.conjL hc) (.conjL ht)
  have ht' := PowerSetLogic.subst_base t d a (eq_symm ha) (.conjR ht)
  exact .conjI ha (PowerSetLogic.unique c t a he (.conjR hc) ht')
}

formula_proofs FormulaCodeCarrier.exists_carrier {
theorem exists_carrier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) : Derives Γ (existsCarrier w) := by
  have hp : Derives Γ (Source.SetLanguage.powerSet.rename Fin.elim0) :=
    .hyp (hZ _ ⟨_, Source.SetLanguage.IsZFAxiom.powerSet, rfl⟩)
  have heA := power_instance w hp
  obtain_object A := powerOf (Fin.last m) w.castSucc from heA in Ξ : Γ
  carry_facts Ξ via (under · A) with [hp ⇒ hp1 : (Source.SetLanguage.powerSet.rename Fin.elim0) by_simp [Formula.raise, closed_rename]]
  have heC := power_instance (Fin.last m) hp1
  obtain_object hC : C from heC in Δ : Ξ
  have hA : Derives Ξ A := .hyp (Or.inl rfl)
  carry_facts Δ via (under · C) with [hA ⇒ hA2 normalize [A, Formula.raise, powerOf_rename]]
  have hout : Derives Δ (existsCarrier w.castSucc.castSucc) := by
    apply Derives.exI (Fin.last m).castSucc
    apply Derives.exI (Fin.last (m+1))
    simp only [Formula.instantiate, carrier_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hA2 hC
  simpa only [Formula.raise, existsCarrier_rename] using hout
}

formula_proofs FormulaCodeCarrier.typed_of_code {
theorem typed_of_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b f : Fin m)
    (hc : Derives Γ (carrier w a c)) (ht : Derives Γ (formulaCode w n b f)) : Derives Γ (typed w c n b f) := by
  obtain_objects 2, B := body w n b f in Δ : Γ
    via (eliminate_code w n b f _ ht)
  carry_facts Δ via (OrderedPairElimination.under_two · B) with [hc ⇒ hc2 normalize [Formula.raise, carrier_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have he := unique (ZFContext.under_two hZ B) _ _ _ _ _ (.conjL hB) hc2
  close_raised [typed_rename] from FormulaCodeTransport.typed_carrier _ _ _ _ _ _ (.conjR he) (.conjR hB)
}

formula_proofs FormulaCodeCarrier.code_iff_typed {
theorem code_iff_typed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b f : Fin m)
    (hc : Derives Γ (carrier w a c)) : Derives Γ ((formulaCode w n b f).iff (typed w c n b f)) := by
  apply Derives.conjImpI
  · exact typed_of_code (ZFContext.add hZ _) w a c n b f (add hc _) (.hyp (Or.inl rfl))
  · exact intro_code w a c n b f (add hc _) (.hyp (Or.inl rfl))
}
end PPAC.Migration.Internal.FormulaCodeCarrier
