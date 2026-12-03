
import PPAC.Migration.ForcingNegMemberProof
import PPAC.Migration.InternalProofQuantifier
import PPAC.Migration.Internal.SyntaxTopFormulaLogicalEndpoints

/-! Actual guarded reflexivity proofs in the original internal proof system.
The common background contains the CARRIER-GUARDED reflexivity row, together
with the actual P-in-V member. No proof or truth of that background is used.
All code and proof witnesses are internal; no new proof kernel is introduced. -/
namespace PPAC.Migration.ForcingRelationGuardProof
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open InternalProofConjunction (proved proved_rename)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem project {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (right : Bool)
    (w z b A B C : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b))
    (hC : Derives Γ (formulaCode w C z b))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 5 w (SyntaxAtomSyntax.two A B) C)) :
    Derives Γ (implication test w z b C (if right then B else A)) := by
  cases right
  · change Derives Γ (implication test w z b C A)
    obtain_object hQ0 : Q0 := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two C.castSucc A.castSucc) (Fin.last m))
      from (SyntaxConstructors.exists_constructor hZ 2 7 w (SyntaxAtomSyntax.two C A) hw (.conjI (.conjL (FormulaCodeProperties.guards w C z b hC)) (.conjI (.conjL (FormulaCodeProperties.guards w A z b hA)) (.eqRefl w)))) in Δ1 : Γ
    have hProof := InternalProofTemplates.projection_axiom (ZFContext.under hZ Q0) test false w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc C.castSucc (Fin.last m) (by simpa only [Formula.raise, omega_rename] using (under hw Q0)) (by simpa only [Formula.raise, empty_rename] using (under hz Q0)) (by simpa only [Formula.raise, formulaCode_rename] using (under hA Q0)) (by simpa only [Formula.raise, formulaCode_rename] using (under hB Q0)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under hc Q0)) (.conjR hQ0)
    have hout : Derives Δ1 (implication test w.castSucc z.castSucc b.castSucc C.castSucc A.castSucc) := by
      apply Derives.exI (Fin.last m)
      have hPair : Derives Δ1 ((SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two C.castSucc A.castSucc) (Fin.last m)).conj (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))) := .conjI (.conjR hQ0) hProof
      exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hPair
    exact of_eq (by simp only [Formula.raise, implication_rename]) hout

  · change Derives Γ (implication test w z b C B)
    obtain_object hQ0 : Q0 := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two C.castSucc B.castSucc) (Fin.last m))
      from (SyntaxConstructors.exists_constructor hZ 2 7 w (SyntaxAtomSyntax.two C B) hw (.conjI (.conjL (FormulaCodeProperties.guards w C z b hC)) (.conjI (.conjL (FormulaCodeProperties.guards w B z b hB)) (.eqRefl w)))) in Δ1 : Γ
    have hProof := InternalProofTemplates.projection_axiom (ZFContext.under hZ Q0) test true w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc C.castSucc (Fin.last m) (by simpa only [Formula.raise, omega_rename] using (under hw Q0)) (by simpa only [Formula.raise, empty_rename] using (under hz Q0)) (by simpa only [Formula.raise, formulaCode_rename] using (under hA Q0)) (by simpa only [Formula.raise, formulaCode_rename] using (under hB Q0)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under hc Q0)) (.conjR hQ0)
    have hout : Derives Δ1 (implication test w.castSucc z.castSucc b.castSucc C.castSucc B.castSucc) := by
      apply Derives.exI (Fin.last m)
      have hPair : Derives Δ1 ((SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two C.castSucc B.castSucc) (Fin.last m)).conj (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))) := .conjI (.conjR hQ0) hProof
      exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hPair
    exact of_eq (by simp only [Formula.raise, implication_rename]) hout

theorem chain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B C : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b)) (hC : Derives Γ (formulaCode w C z b))
    (hp : Derives Γ (implication test w z b A B)) (hq : Derives Γ (implication test w z b B C)) :
    Derives Γ (implication test w z b A C) := by
  obtain_object hQ0 : Q0 := (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two A.castSucc B.castSucc) (Fin.last m)).conj (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))
    from hp in Δ1 : Γ
  obtain_object hQ1 : Q1 := (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two B.castSucc.castSucc C.castSucc.castSucc) (Fin.last (m+1))).conj (proved test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)))
    from (of_eq (implication_rename test w z b B C Fin.castSucc) (under hq Q0)) in Δ2 : Δ1
  obtain_object hQ2 : Q2 := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc.castSucc (SyntaxAtomSyntax.two A.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc) (Fin.last (m+2)))
    from (SyntaxConstructors.exists_constructor (ZFContext.under (ZFContext.under hZ Q0) Q1) 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two A.castSucc.castSucc C.castSucc.castSucc) (by simpa only [Formula.raise, omega_rename] using (under (under hw Q0) Q1)) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc.castSucc A.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under (under hA Q0) Q1)))) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc.castSucc C.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under (under hC Q0) Q1)))) (.eqRefl w.castSucc.castSucc)))) in Δ3 : Δ2
  have hProof := InternalProofImplication.compose (ZFContext.under (ZFContext.under (ZFContext.under hZ Q0) Q1) Q2) test w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc B.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)) (by simpa only [Formula.raise, omega_rename] using (under (under (under hw Q0) Q1) Q2)) (by simpa only [Formula.raise, empty_rename] using (under (under (under hz Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hA Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hB Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hC Q0) Q1) Q2)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (under (.conjL hQ0) Q1) Q2)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (.conjL hQ1) Q2)) (.conjR hQ2) (by simpa only [Formula.raise, proved_rename] using (under (under (.conjR hQ0) Q1) Q2)) (by simpa only [Formula.raise, proved_rename] using (under (.conjR hQ1) Q2))
  have hout : Derives Δ3 (implication test w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc) := by
    apply Derives.exI (Fin.last (m+2))
    have hPair : Derives Δ3 ((SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc.castSucc (SyntaxAtomSyntax.two A.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc) (Fin.last (m+2))).conj (proved test w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc (Fin.last (m+2)))) := .conjI (.conjR hQ2) hProof
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hPair
  exact of_eq (by simp only [Formula.raise, implication_rename]) hout

theorem instantiate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A F term N U G : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hN : Derives Γ (formulaCode w N z b))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A term F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hp : Derives Γ (implication test w z b G U)) :
    Derives Γ (implication test w z b G N) := by
  obtain_object hQ0 : Q0 := (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc U.castSucc) (Fin.last m)).conj (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))
    from hp in Δ1 : Γ
  obtain_object hQ1 : Q1 := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc N.castSucc.castSucc) (Fin.last (m+1)))
    from (SyntaxConstructors.exists_constructor (ZFContext.under hZ Q0) 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc N.castSucc) (by simpa only [Formula.raise, omega_rename] using (under hw Q0)) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc G.castSucc z.castSucc b.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under hG Q0)))) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc N.castSucc z.castSucc b.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under hN Q0)))) (.eqRefl w.castSucc)))) in Δ2 : Δ1
  have hProof := InternalProofQuantifier.guarded_eliminate (ZFContext.under (ZFContext.under hZ Q0) Q1) test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc F.castSucc.castSucc term.castSucc.castSucc N.castSucc.castSucc U.castSucc.castSucc G.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) (by simpa only [Formula.raise, omega_rename] using (under (under hw Q0) Q1)) (by simpa only [Formula.raise, empty_rename] using (under (under hz Q0) Q1)) (by simpa only [Formula.raise, SyntaxTopFormulaSyntax.instantiated_rename] using (under (under hi Q0) Q1)) (by simpa only [Formula.raise, SyntaxLogicalSyntax.singleCode_rename] using (under (under hu Q0) Q1)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under hG Q0) Q1)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (.conjL hQ0) Q1)) (.conjR hQ1) (by simpa only [Formula.raise, proved_rename] using (under (.conjR hQ0) Q1))
  have hout : Derives Δ2 (implication test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc G.castSucc.castSucc N.castSucc.castSucc) := by
    apply Derives.exI (Fin.last (m+1))
    have hPair : Derives Δ2 ((SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc N.castSucc.castSucc) (Fin.last (m+1))).conj (proved test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)))) := .conjI (.conjR hQ1) hProof
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hPair
  exact of_eq (by simp only [Formula.raise, implication_rename]) hout

/-- Code data for the SAME common background. U is ALL(Dm -> Do), and
B is Rest AND U. Both native instances are the actual original guard outputs.
This describes codes, never truth or provability of G, B, U, M or O. -/
def row {m} (w z T C P V Rest B sym E G Dm Do F U M O : Fin m) : Formula m :=
  (InternalProofBackground.data w z T P V B sym E G).conj
    ((SyntaxNodeSyntax.constructor 2 5 w (SyntaxAtomSyntax.two Rest U) B).conj
      ((SyntaxLogicalSyntax.singleCode 9 w F U).conj
        ((SyntaxLogicalSyntax.binaryCode 2 w Dm Do F).conj
          ((SyntaxTopFormulaSyntax.instantiated w z T C P Dm M).conj
            ((SyntaxTopFormulaSyntax.instantiated w z T C P Do O).conj
              (ForcingMemberGuardOpening.result w P V M))))))

derive_rename row {m l} (w z T C P V Rest B sym E G Dm Do F U M O) with ρ using
  [Formula.rename, InternalProofBackground.data_rename, SyntaxNodeSyntax.constructor_rename,
   SyntaxAtomSyntax.two_map, SyntaxLogicalSyntax.singleCode_rename, SyntaxLogicalSyntax.binaryCode_rename,
   SyntaxTopFormulaSyntax.instantiated_rename, ForcingMemberGuardOpening.result_rename]

end PPAC.Migration.ForcingRelationGuardProof
