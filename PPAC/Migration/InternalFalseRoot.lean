import PPAC.Migration.InternalProofOperations
import PPAC.Migration.InternalProofConjunction
import PPAC.Migration.Internal.WeakenFreeProgramCorrectness
import PPAC.Migration.Internal.SyntaxRenameNullary
import PPAC.Migration.OmegaInduction
import PPAC.Migration.InternalConsistency
import PPAC.Migration.ForcingOpenCode
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary

/-! Project an actual open falsum proof to the unchanged original closed Root.
Existing constant weakening and strengthening are consumed. The number of free
slots is an INTERNAL omega value; closure uses existing object omega induction,
not an external Lean Nat iteration. No new proof kernel or evaluator. -/
namespace PPAC.Migration.InternalFalseRoot
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- The unchanged original closed proof root, with an internal proof code. -/
def closed {m} (test : Formula 1) (w F : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj (ProofTreeEntrySyntax.root test w.castSucc (Fin.last m) F.castSucc))
derive_rename closed {m l} (test : Formula 1) (w F : Fin m) (r : Fin m → Fin l) by
  simp only [closed, Formula.rename, ProofTreeEntryFacts.root_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
theorem close_empty {m} {Γ : Context m} (test : Formula 1) (w z b F : Fin m)
    (hb : Derives Γ (empty b)) (hp : Derives Γ (InternalProofConjunction.proved test w z b F)) : Derives Γ (closed test w F) := by
  let E := (Formula.mem (Fin.last m) w.castSucc).conj
    ((InternalMPProof.annotated test w.castSucc z.castSucc b.castSucc F.castSucc (Fin.last m)).conj
      ((empty b.castSucc).imp (ProofTreeEntrySyntax.root test w.castSucc (Fin.last m) F.castSucc)))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) hp
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hr := Derives.impE (.conjR (.conjR hE)) (of_eq (empty_rename b Fin.castSucc) (under hb E))
  have out : Derives Δ (closed test w.castSucc F.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, ProofTreeEntryFacts.root_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjL hE) hr)
  exact of_eq (closed_rename test w F Fin.castSucc).symm out

private theorem contradiction_of_root {m} {Γ : Context m} (target : Bool) (w p F : Fin m)
    (hq : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (hr : Derives Γ (ProofTreeEntrySyntax.root (OriginalAxiomCodeTest.test target) w p F)) :
    Derives Γ (InternalConsistency.contradiction target w p) := by
  apply Derives.exI F
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, PureQuotationSyntax.formula_rename,
    ProofTreeEntryFacts.root_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hq hr)

private theorem inconsistentAt_rename {m l} (target : Bool) (w : Fin m) (r : Fin m → Fin l) :
    (InternalConsistency.inconsistentAt target w).rename r = InternalConsistency.inconsistentAt target (r w) := by
  simp only [InternalConsistency.inconsistentAt, InternalConsistency.contradiction, Formula.rename,
    PureQuotationSyntax.formula_rename, ProofTreeEntryFacts.root_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Directly consume the same falsum quotation and closed Root used in the
final Con contract. No alternate contradiction code or proof checker. -/
theorem inconsistent_of_closed {m} {Γ : Context m} (target : Bool) (w F : Fin m)
    (hq : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (hc : Derives Γ (closed (OriginalAxiomCodeTest.test target) w F)) :
    Derives Γ (InternalConsistency.inconsistentAt target w) := by
  let E := (Formula.mem (Fin.last m) w.castSucc).conj
    (ProofTreeEntrySyntax.root (OriginalAxiomCodeTest.test target) w.castSucc (Fin.last m) F.castSucc)
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) hc
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hq1 := of_eq (PureQuotationSyntax.formula_rename (.falsum : PureSyntaxQuotation.Fm [] []) w F Fin.castSucc) (under hq E)
  have hcontr := contradiction_of_root target w.castSucc (Fin.last m) F.castSucc hq1 (.conjR hE)
  have out : Derives Δ (InternalConsistency.inconsistentAt target w.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, InternalConsistency.contradiction, Formula.rename,
      PureQuotationSyntax.formula_rename, ProofTreeEntryFacts.root_rename, Formula.liftRen,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjL hE) hcontr)
  exact of_eq (inconsistentAt_rename target w Fin.castSucc).symm out

end PPAC.Migration.InternalFalseRoot
