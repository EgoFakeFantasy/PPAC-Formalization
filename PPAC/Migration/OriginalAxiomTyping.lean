import PPAC.Migration.OriginalAxiomCodeTest
import PPAC.Migration.Internal.PureQuotationFormulaTyping
import PPAC.Migration.Internal.ProofTheoryNode

/-! Closed conclusion typing for the ACTUAL original ZF/U axiom test.
Pinned dependencies: the original native axiom certificate table and
ObjectProofNode.theoryShape. Consumer: the theory branch of internal proof
induction. Schema bodies, counts and accepted rows range over arbitrary internal
codes. CheckerModelSoundness uses this typing step in the proof of the internal
consistency implication in CheckerConsistency. -/
namespace PPAC.Migration.OriginalAxiomTyping
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open OriginalAxiomCodeTest
open SyntaxRenameQuerySyntax (of_eq)

private theorem quotation_closed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (input : PureSyntaxQuotation.Fm [] []) (w f : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (PureQuotationSyntax.formula input w f)) :
    Derives Γ (closedCode w f) := by
  obtain_object hB : B := (Formula.mem (Fin.last m) w.castSucc).conj (empty (Fin.last m))
    from (SyntaxNumerals.exists_numeral hZ 0 w hw) in Δ : Γ
  move_facts (under · B) with [hw => hw1, hf => hf1 : PureQuotationSyntax.formula_rename]
  have ht := PureQuotationFormulaTyping.formula_type (ZFContext.under hZ B) input
    w.castSucc (Fin.last m) (Fin.last m) f.castSucc hw1 (.conjR hB) (.conjR hB) hf1
  have ho : Derives Δ (closedCode w.castSucc f.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, empty_rename,
      FormulaCodeSyntax.formulaCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.conjI (.conjR hB) ht)
  exact of_eq (closedCode_rename w f Fin.castSucc).symm ho

theorem table_typed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (target : Bool) (w c f : Fin m) (hw : Derives Γ (omega w))
    (h : Derives Γ (table target w c f)) : Derives Γ (closedCode w f) := by
  apply Derives.disjE h
  · apply ProofTreeRootSyntax.disjoin_elim _ _ (.hyp (Or.inl rfl))
    intro q hq
    obtain ⟨kind, _, rfl⟩ := List.mem_map.mp hq
    apply Derives.impI
    exact quotation_closed (ZFContext.add (ZFContext.add hZ _) _)
      (NativeAxiomCertificateData.fixedFormula kind) w f (add (add hw _) _)
      (.conjR (.hyp (Or.inl rfl)))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact schemaBranch_typed (ZFContext.add (ZFContext.add hZ _) _) false w c f
        (add (add hw _) _) (.hyp (Or.inl rfl))
    · exact schemaBranch_typed (ZFContext.add (ZFContext.add hZ _) _) true w c f
        (add (add hw _) _) (.hyp (Or.inl rfl))

/-- Consume the exact axiom query in the original six-rule theory node. -/
theorem query_typed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (target : Bool) (w c f : Fin m) (hw : Derives Γ (omega w))
    (h : Derives Γ (OriginalAxiomExprQuery.rowQuery (test target) 2 0 w (SetLanguage.args2 c f))) :
    Derives Γ (closedCode w f) := by
  let B := (SyntaxNodeSyntax.constructor 2 0 w.castSucc
    (SetLanguage.args2 c.castSucc f.castSucc) (Fin.last m)).conj
      (AxiomTestSyntax.holds (test target) (Fin.last m))
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) h
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw B)
  have hrow := Derives.impE (.conjL (test_iff_row (ZFContext.under hZ B) target
    w.castSucc (Fin.last m) hw1)) (.conjR hB)
  have ht := Derives.impE (.conjL (row_at (ZFContext.under hZ B) target w.castSucc
    (Fin.last m) c.castSucc f.castSucc hw1 (.conjL hB))) hrow
  exact of_eq (closedCode_rename w f Fin.castSucc).symm
    (table_typed (ZFContext.under hZ B) target w.castSucc c.castSucc f.castSucc hw1 ht)

end PPAC.Migration.OriginalAxiomTyping
