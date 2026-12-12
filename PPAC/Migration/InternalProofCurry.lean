import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.InternalProofImplication
import PPAC.Migration.InternalProofBackground
import PPAC.Migration.ForcingRelationGuardProof

/-! Original K/S/AND11 proof production discharges a LOCAL conjunction.
All intermediate formula codes and proof witnesses are constructed internally.
No G/A/D truth, desired output code or desired proof is supplied. -/
namespace PPAC.Migration.InternalProofCurry
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode)
open InternalProofConjunction (proved)
open InternalProofBackground (implication implication_rename implication_witness)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] NaturalRecursionSyntax.matrix

def data {m} (w G A C D I : Fin m) (v : Fin 6 → Fin m) : Formula m :=
  (SyntaxLogicalSyntax.binaryCode 2 w (A) (C) (v 0)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (A) (D) (v 1)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (A) (I) (v 2)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 0) (v 1) (v 3)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (G) (v 0) (v 4)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (G) (v 1) (v 5)))))))

model_theorem at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A C D I : Fin m) (v : Fin 6 → Fin m)
    ⟪codedImplicationContext⟫
    (hC : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w G A C))
    (hI : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w C D I))
    (hp : Derives Γ (proved test w z b I))
    (hc : Derives Γ (data w G A C D I v)) : Derives Γ (proved test w z b (v 5)) := by
  read_conjunction hc as ⟨c0, c1, c2, c3, c4, c5⟩
  have hCt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w z b G A C hw hC)) (.conjI (.conjR (FormulaCodeProperties.guards w G z b hG)) (.conjI hG hA))
  have hIt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b C D I hw hI)) (.conjI (.conjR (FormulaCodeProperties.guards w C z b hCt)) (.conjI hCt hD))
  have ht0 := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b A C (v 0) hw c0)) (.conjI (.conjR (FormulaCodeProperties.guards w A z b hA)) (.conjI hA hCt))
  have ht1 := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b A D (v 1) hw c1)) (.conjI (.conjR (FormulaCodeProperties.guards w A z b hA)) (.conjI hA hD))
  have pK := InternalProofImplication.weaken_proof hZ test w z b A I (v 2) hw hz hA hIt c2 hp
  have pS := InternalProofImplication.map_from_left hZ test w z b A C D (v 0) I (v 1) (v 2) (v 3) hw hz hA hCt hD c0 hI c1 c2 c3 pK
  have pAnd := InternalProofConjunction.conjunction_axiom hZ test w z b G A C (v 0) (v 4) hw hz hG hA hC c0 c4
  exact InternalProofImplication.compose hZ test w z b G (v 0) (v 1) (v 4) (v 3) (v 5) hw hz hG ht0 ht1 c4 c3 c5 pAnd pS

source_relation result {m l} (test : Formula 1) (w z b G A D : Fin m) via ρ :=
  ⟪∃ x, SyntaxLogicalSyntax.binaryCode(2, w, A, D, x) ∧ implication(test, w, z, b, G, x)⟫

model_theorem produce {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A C D I : Fin m)
    ⟪codedImplicationContext⟫
    (hC : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w G A C))
    (hI : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w C D I))
    (hp : Derives Γ (proved test w z b I)) : Derives Γ (result test w z b G A D) := by
  have hCt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w z b G A C hw hC)) (.conjI (.conjR (FormulaCodeProperties.guards w G z b hG)) (.conjI hG hA))
  have hIt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b C D I hw hI)) (.conjI (.conjR (FormulaCodeProperties.guards w C z b hCt)) (.conjI hCt hD))
  -- The six witnesses follow exactly the operand order of data.
  obtain_zf hZ ⟨AC, hAC⟩ from (implication_witness hZ hw hA hCt)
    lifting [] keeping [hw, hz, hG, hA, hD, hC, hI, hp, hIt]
  read_conjunction hAC as ⟨_, c0, t0⟩
  obtain_zf hZ ⟨AD, hAD⟩ from (implication_witness hZ hw hA hD)
    lifting [] keeping [hw, hz, hG, hA, hD, hC, hI, hp, hIt, c0, t0]
  read_conjunction hAD as ⟨_, c1, t1⟩
  obtain_zf hZ ⟨AI, hAI⟩ from (implication_witness hZ hw hA hIt)
    lifting [AD] keeping [hw, hz, hG, hA, hD, hC, hI, hp, c0, t0, c1, t1]
  have c2 := Derives.conjL (.conjR hAI)
  obtain_zf hZ ⟨S, hS⟩ from (implication_witness hZ hw t0 t1)
    lifting [AD] keeping [hw, hz, hG, hA, hD, hC, hI, hp, c0, t0, c1, t1, c2]
  have c3 := Derives.conjL (.conjR hS)
  obtain_zf hZ ⟨GAC, hGAC⟩ from (implication_witness hZ hw hG t0)
    lifting [AD] keeping [hw, hz, hG, hA, hD, hC, hI, hp, c0, c1, t1, c2, c3]
  have c4 := Derives.conjL (.conjR hGAC)
  obtain_zf hZ ⟨GAD, hGAD⟩ from (implication_witness hZ hw hG t1)
    lifting [AD] keeping [hw, hz, hG, hA, hD, hC, hI, hp, c0, c1, c2, c3, c4]
  have c5 := Derives.conjL (.conjR hGAD)
  have hProof := at_codes hZ test _ _ _ _ _ _ _ _ (slot (m := m) 6) hw hz hG hA hD hC hI hp
    (.conjI c0 (.conjI c1 (.conjI c2 (.conjI c3 (.conjI c4 c5)))))
  have hImp := InternalProofBackground.implication_of_proved c5 hProof
  conv => arg 2; simp only [Formula.raise, result_rename]
  apply Derives.exI AD
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxLogicalSyntax.binaryCode_rename,
    implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] <;> rfl) (.conjI c1 hImp)

/-- Consume the legitimate existential parent proof directly; no proof-code
witness or final implication code is chosen outside the object theory. -/
model_theorem from_implication {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A C D : Fin m)
    ⟪codedImplicationContext⟫
    (hC : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w G A C))
    (hp : Derives Γ (implication test w z b C D)) : Derives Γ (result test w z b G A D) := by
  obtain_zf hZ ⟨I, hE⟩ from hp lifting [w z b G A C D] keeping [hw, hz, hG, hA, hD, hC]
  close_raised [result_rename] from
    produce hZ test w z b G A C D I hw hz hG hA hD hC (.conjL hE) (.conjR hE)

source_relation doubleData {m l} (test : Formula 1) (w z b G A B D J K : Fin m) via ρ :=
  ⟪SyntaxLogicalSyntax.binaryCode(2, w, B, D, J) ∧ SyntaxLogicalSyntax.binaryCode(2, w, A, J, K)
    ∧ implication(test, w, z, b, G, K)⟫

def doubleBody {m} (test : Formula 1) (w z b G A B D : Fin m) : Formula (m+2) :=
  doubleData test (old 2 w) (old 2 z) (old 2 b) (old 2 G) (old 2 A) (old 2 B) (old 2 D) (slot 2 0) (slot 2 1)
def doubleResult {m} (test : Formula 1) (w z b G A B D : Fin m) : Formula m := existsMany 2 (doubleBody test w z b G A B D)

derive_rename doubleResult {m l} (test : Formula 1) (w z b G A B D : Fin m) (ρ : Fin m → Fin l) by
  simp only [doubleResult, existsMany_rename, doubleBody, doubleData_rename, lift_old, lift_slot]

/-- Discharge BOTH local antecedents in their source order. Fixed G is kept
unchanged; native mode3/forall can subsequently check actual freshness. -/
family_theorem twice {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A B C1 C2 D : Fin m)
    ⟪codedImplicationContext [hD => hB, D => B]⟫ (hD : Derives Γ (formulaCode w D z b))
    (hc1 : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w G A C1))
    (hc2 : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w C1 B C2))
    (hp : Derives Γ (implication test w z b C2 D)) : Derives Γ (doubleResult test w z b G A B D) := by
  have hC1 := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w z b G A C1 hw hc1)) (.conjI (.conjR (FormulaCodeProperties.guards w G z b hG)) (.conjI hG hA))
  have he := from_implication hZ test w z b C1 B C2 D hw hz hC1 hB hD hc2 hp
  obtain_zf hZ ⟨J, hE⟩ from he lifting [w z b G A B C1 D] keeping [hw, hz, hG, hA, hB, hD, hc1]
  have hBJ := Derives.conjL hE
  have hJ := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b B D J hw hBJ))
    (.conjI (.conjR (FormulaCodeProperties.guards w B z b hB)) (.conjI hB hD))
  have hNext := from_implication hZ test w z b G A C1 J hw hz hG hA hJ hc1 (.conjR hE)
  obtain_zf hZ ⟨K, hF⟩ from hNext lifting [J] keeping [hBJ]
  conv => arg 2; simp only [Formula.raise, doubleResult_rename]
  apply HornBinderRules.intro_many 2 _ (SetLanguage.args2 J K)
  exact of_eq (by simp only [doubleBody, doubleData_rename, assign_old, assign_slot] <;> rfl) (.conjI hBJ hF)

end PPAC.Migration.InternalProofCurry
