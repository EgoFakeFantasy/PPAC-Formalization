import PPAC.Migration.ForcingGuardOpening
import PPAC.Migration.InternalProofImplication

/-! Consume the ACTUAL full original negative compiler and both real mixed
operations. The canonical member-guard proof removes its SAME final member
antecedent using the EXISTING original S/MP producer. All 21 original compiler,
shell and two-stage field witnesses remain internal and are eliminated.
The relation guard is retained; no relation validity, regularity, normalized
forcing MP or final Con is asserted. G is never assumed true or proved. -/
namespace PPAC.Migration.ForcingNegMemberProof
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open InternalProofConjunction (proved proved_rename)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem discharge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G M Rest Y : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hY : Derives Γ (formulaCode w Y z b))
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two M Rest) Y))
    (hm : Derives Γ (implication test w z b G M))
    (hp : Derives Γ (implication test w z b G Y)) :
    Derives Γ (implication test w z b G Rest) := by
  have hTypes := Derives.impE (.conjL (FormulaCodeKnownLogical.binary2_iff hZ w z b M Rest Y hw hCtor)) hY
  have hMT := Derives.conjL (.conjR hTypes)
  have hRT := Derives.conjR (.conjR hTypes)
  let I := (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc M.castSucc) (Fin.last m)).conj
    (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))
  let Δ1 := Context.add I (Context.image Formula.raise Γ)
  apply Derives.exE (p := I) hm
  have hI : Derives Δ1 I := .hyp (Or.inl rfl)
  let L := (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc Y.castSucc.castSucc) (Fin.last (m+1))).conj
    (proved test w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)))
  let Δ2 := Context.add L (Context.image Formula.raise Δ1)
  apply Derives.exE (p := L) (of_eq (implication_rename test w z b G Y Fin.castSucc) (under hp I))
  have hL : Derives Δ2 L := .hyp (Or.inl rfl)
  have hZ2 := ZFContext.under (ZFContext.under hZ I) L
  have hw2 : Derives Δ2 (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw I) L)
  have hG2 : Derives Δ2 (formulaCode w.castSucc.castSucc G.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc) := of_eq (by simp only [Formula.raise, formulaCode_rename]) (under (under hG I) L)
  have hRT2 : Derives Δ2 (formulaCode w.castSucc.castSucc Rest.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc) := of_eq (by simp only [Formula.raise, formulaCode_rename]) (under (under hRT I) L)
  have he := SyntaxConstructors.exists_constructor hZ2 2 7 w.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc Rest.castSucc.castSucc) hw2
    (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hG2)) (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hRT2)) (.eqRefl _)))
  let K := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj
    (SyntaxNodeSyntax.constructor 2 7 w.castSucc.castSucc.castSucc (SyntaxAtomSyntax.two G.castSucc.castSucc.castSucc Rest.castSucc.castSucc.castSucc) (Fin.last (m+2)))
  let Δ3 := Context.add K (Context.image Formula.raise Δ2)
  apply Derives.exE (p := K) he
  have hK : Derives Δ3 K := .hyp (Or.inl rfl)
  have hI3 := under (under hI L) K
  have hL3 := under hL K
  have lift3 {X : Formula m} (hX : Derives Γ X) : Derives Δ3 X.raise.raise.raise := under (under (under hX I) L) K
  have hProof := InternalProofImplication.distribute (ZFContext.under hZ2 K) test
    w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc
    G.castSucc.castSucc.castSucc M.castSucc.castSucc.castSucc Rest.castSucc.castSucc.castSucc
    (Fin.last m).castSucc.castSucc Y.castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last (m+1)).castSucc
    (of_eq (by simp only [Formula.raise, omega_rename]) (lift3 hw))
    (of_eq (by simp only [Formula.raise, empty_rename]) (lift3 hz))
    (of_eq (by simp only [Formula.raise, formulaCode_rename]) (lift3 hG))
    (of_eq (by simp only [Formula.raise, formulaCode_rename]) (lift3 hMT))
    (of_eq (by simp only [Formula.raise, formulaCode_rename]) (lift3 hRT))
    (of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (.conjL hI3))
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (lift3 hCtor))
    (.conjR hK)
    (of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (.conjL hL3))
    (of_eq (by simp only [proved_rename]) (.conjR hL3))
    (of_eq (by simp only [proved_rename]) (.conjR hI3))
  have hout : Derives Δ3 (implication test w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc G.castSucc.castSucc.castSucc Rest.castSucc.castSucc.castSucc) := by
    apply Derives.exI (Fin.last (m+2))
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjR hK) hProof)
  exact of_eq (by simp only [Formula.raise, implication_rename]) hout

end PPAC.Migration.ForcingNegMemberProof
