
import PPAC.Migration.ForcingNegMemberProof
import PPAC.Migration.InternalProofQuantifier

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

model_hypotheses codedImplicationContext :=
  (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
  (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
  (hD : Derives Γ (formulaCode w D z b))

theorem with_coded_binary {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (imp : Bool) (w a f P Q : Fin m)
    (hw : Derives Γ (omega w))
    (hP : Derives Γ (formulaCode w P a f)) (hQ : Derives Γ (formulaCode w Q a f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode (if imp then 2 else 0) (r w) (r P) (r Q) C) →
      Derives Δ (formulaCode (r w) C (r a) (r f)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let tag := SyntaxLogicalSyntax.binaryTag (if imp then 2 else 0)
  let xs := SyntaxAtomSyntax.two P Q
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w P a f hP)
  have hFiber : Derives Γ (FormulaCodeConstructSyntax.typedFiber 2 tag w xs a f) := by
    cases imp
    · exact FormulaCodeConstructors.binary0 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
    · exact FormulaCodeConstructors.binary2 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
  refine NativeProofQuotation.eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 tag (r w) (fun i => r (xs i)) (v 0) (r a) (r f)))
    (FormulaCodeConstruct.exists_of_fiber 2 tag w xs a f hFiber) out ?_
  intro l Δ r v hZ1 lift hv
  exact use r (v 0) hZ1 lift
    (of_eq (congrArg (fun args => SyntaxNodeSyntax.constructor 2 tag (r w) args (v 0))
      (SyntaxAtomSyntax.two_map P Q r)) (.conjL (.conjR hv))) (.conjR (.conjR hv))

/-- Build the implication code, perform the checked rule at this code, and
    package its proof in the same object context. -/
theorem derive_implication {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B : Fin m) (hw : Derives Γ (omega w))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b))
    (rule : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (I : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (r A) (r B) I) →
      Derives Δ (proved test (r w) (r z) (r b) I)) : Derives Γ (implication test w z b A B) := by
  refine with_coded_binary zf true w z b A B hw hA hB _ ?_
  intro l Δ r I zf₁ move hI _
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (InternalProofBackground.implication_of_proved hI (rule r I zf₁ (fun h => move h) hI))

family_theorem project {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (right : Bool)
    (w z b A B C : Fin m) ⟪codedImplicationContext [hG => hA, G => A, hA => hB, A => B, hD => hC, D => C]⟫
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 5 w (SyntaxAtomSyntax.two A B) C)) :
    Derives Γ (implication test w z b C (if right then B else A)) := by
  let selected := if right then B else A
  have typed : Derives Γ (formulaCode w selected z b) := by cases right <;> assumption
  refine derive_implication hZ test w z b C selected hw hC typed ?_
  intro l Δ r I zf move hI
  move_facts move with [hw => omega', hz => zero' : empty_rename, hA => leftType, hB => rightType]
  have conjunct : Derives Δ (SyntaxNodeSyntax.constructor 2 5 (r w) (SyntaxAtomSyntax.two (r A) (r B)) (r C)) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (move hc)
  cases right
  · exact InternalProofTemplates.projection_axiom zf test false _ _ _ _ _ _ _ omega' zero' leftType rightType conjunct hI
  · exact InternalProofTemplates.projection_axiom zf test true _ _ _ _ _ _ _ omega' zero' leftType rightType conjunct hI

theorem chain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B C : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b)) (hC : Derives Γ (formulaCode w C z b))
    (hp : Derives Γ (implication test w z b A B)) (hq : Derives Γ (implication test w z b B C)) :
    Derives Γ (implication test w z b A C) := by
  obtain_object hQ0 : Q0 from hp in Δ1 : Γ
  obtain_object hQ1 : Q1 from (of_eq (implication_rename test w z b B C Fin.castSucc) (under hq Q0)) in Δ2 : Δ1
  obtain_object hQ2 : Q2 := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc.castSucc (SyntaxAtomSyntax.two A.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc) (Fin.last (m+2)))
    from (SyntaxConstructors.exists_constructor (ZFContext.under (ZFContext.under hZ Q0) Q1) 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two A.castSucc.castSucc C.castSucc.castSucc) (by simpa only [Formula.raise, omega_rename] using (under (under hw Q0) Q1)) (.conjI (.conjL (raised_coords% FormulaCodeProperties.guards 2 (w A z b) (by simpa only [Formula.raise, formulaCode_rename] using (under (under hA Q0) Q1)))) (.conjI (.conjL (raised_coords% FormulaCodeProperties.guards 2 (w C z b) (by simpa only [Formula.raise, formulaCode_rename] using (under (under hC Q0) Q1)))) (.eqRefl w.castSucc.castSucc)))) in Δ3 : Δ2
  have hProof := InternalProofImplication.compose (ZFContext.under (ZFContext.under (ZFContext.under hZ Q0) Q1) Q2) test w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc B.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)) (by simpa only [Formula.raise, omega_rename] using (under (under (under hw Q0) Q1) Q2)) (by simpa only [Formula.raise, empty_rename] using (under (under (under hz Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hA Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hB Q0) Q1) Q2)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under (under hC Q0) Q1) Q2)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (under (.conjL hQ0) Q1) Q2)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (.conjL hQ1) Q2)) (.conjR hQ2) (by simpa only [Formula.raise, proved_rename] using (under (under (.conjR hQ0) Q1) Q2)) (by simpa only [Formula.raise, proved_rename] using (under (.conjR hQ1) Q2))
  have hout : Derives Δ3 (raised_coords% (implication test) 3 (w z b A C)) := by
    exact InternalProofBackground.implication_of_proved (.conjR hQ2) hProof
  exact of_eq (by simp only [Formula.raise, implication_rename]) hout

theorem instantiate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A F term N U G : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hN : Derives Γ (formulaCode w N z b))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A term F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hp : Derives Γ (implication test w z b G U)) :
    Derives Γ (implication test w z b G N) := by
  obtain_object hQ0 : Q0 from hp in Δ1 : Γ
  obtain_object hQ1 : Q1 := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc N.castSucc.castSucc) (Fin.last (m+1)))
    from (SyntaxConstructors.exists_constructor (ZFContext.under hZ Q0) 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc N.castSucc) (by simpa only [Formula.raise, omega_rename] using (under hw Q0)) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc G.castSucc z.castSucc b.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under hG Q0)))) (.conjI (.conjL (FormulaCodeProperties.guards w.castSucc N.castSucc z.castSucc b.castSucc (by simpa only [Formula.raise, formulaCode_rename] using (under hN Q0)))) (.eqRefl w.castSucc)))) in Δ2 : Δ1
  have hProof := InternalProofQuantifier.guarded_eliminate (ZFContext.under (ZFContext.under hZ Q0) Q1) test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc F.castSucc.castSucc term.castSucc.castSucc N.castSucc.castSucc U.castSucc.castSucc G.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) (by simpa only [Formula.raise, omega_rename] using (under (under hw Q0) Q1)) (by simpa only [Formula.raise, empty_rename] using (under (under hz Q0) Q1)) (by simpa only [Formula.raise, SyntaxTopFormulaSyntax.instantiated_rename] using (under (under hi Q0) Q1)) (by simpa only [Formula.raise, SyntaxLogicalSyntax.singleCode_rename] using (under (under hu Q0) Q1)) (by simpa only [Formula.raise, formulaCode_rename] using (under (under hG Q0) Q1)) (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using (under (.conjL hQ0) Q1)) (.conjR hQ1) (by simpa only [Formula.raise, proved_rename] using (under (.conjR hQ0) Q1))
  have hout : Derives Δ2 (raised_coords% (implication test) 2 (w z b G N)) := by
    exact InternalProofBackground.implication_of_proved (.conjR hQ1) hProof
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
