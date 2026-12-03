import PPAC.Migration.ForcingPreorderPrefix
import PPAC.Migration.InternalProofCurry
import PPAC.Migration.ForcingExistOrderOpening
import PPAC.Migration.ForcingExistDomainOpening
import PPAC.Migration.InternalProofUniversal

/-! Actual proof-context layout for original force_mono/ex.
G0=Pre AND(H0 AND(H1 AND(H2 AND(H3 AND H4)))).
Separate the r-local H0/H3 from Extra/Pre/H1/H2/H4 before fresh forall.
All formulas, code constructors and original Root proofs remain internal.
No background/guard truth or expected rearrangement proof is assumed. -/
namespace PPAC.Migration.ForcingProofContext
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open InternalProofBackground (implication implication_rename)
open InternalProofConjunction (proved proved_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem imp_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (formulaCode w A z b)) (hb : Derives Γ (formulaCode w B z b)) :
    Derives Γ (FormulaCodeConstructSyntax.typedExists 2 7 w (SyntaxAtomSyntax.two A B) z b) :=
  FormulaCodeConstruct.exists_of_fiber 2 7 w (SyntaxAtomSyntax.two A B) z b
    (FormulaCodeConstructors.binary2 hZ w z b A B hw
      (Derives.conjI (Derives.conjR (FormulaCodeProperties.guards w A z b ha)) (Derives.conjI ha hb)))

/-- Conditional conjunction uses ONLY original rule11, existing implication
composition and SAME-background discharge/S+MP. G is never assumed proved. -/
private theorem join_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A B C D I : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b)) (ha : Derives Γ (formulaCode w A z b))
    (hb : Derives Γ (formulaCode w B z b))
    (hc : Derives Γ (binaryCode 0 w A B C))
    (hd : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 7 w (SyntaxAtomSyntax.two B C) D z b))
    (hi : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 7 w (SyntaxAtomSyntax.two A D) I z b))
    (pa : Derives Γ (implication test w z b G A)) (pb : Derives Γ (implication test w z b G B)) :
    Derives Γ (implication test w z b G C) := by
  have pi := InternalProofConjunction.conjunction_axiom hZ test w z b A B C D I hw hz ha hb hc (Derives.conjL hd) (Derives.conjL hi)
  have pad : Derives Γ (implication test w z b A D) := by
    apply Derives.exI I
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (Derives.conjI (Derives.conjL hi) pi)
  have pgd := ForcingRelationGuardProof.chain hZ test w z b G A D hw hz hg ha (Derives.conjR hd) pa pad
  exact ForcingNegMemberProof.discharge hZ test w z b G B C D hw hz hg (Derives.conjR hd) (Derives.conjL hd) pb pgd

private theorem join_after_first {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A B C D : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b)) (ha : Derives Γ (formulaCode w A z b))
    (hb : Derives Γ (formulaCode w B z b))
    (hc : Derives Γ (binaryCode 0 w A B C))
    (hd : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 7 w (SyntaxAtomSyntax.two B C) D z b))
    (pa : Derives Γ (implication test w z b G A)) (pb : Derives Γ (implication test w z b G B)) :
    Derives Γ (implication test w z b G C) := by
  have he := imp_exists hZ w z b A D hw ha (Derives.conjR hd)
  let E := (Formula.mem (Fin.last m) w.castSucc).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 w.castSucc (SyntaxAtomSyntax.two A.castSucc D.castSucc) (Fin.last m) z.castSucc b.castSucc)
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) he
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have out := join_at (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc G.castSucc A.castSucc B.castSucc C.castSucc D.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E))
    (of_eq (formulaCode_rename w G z b Fin.castSucc) (under hg E))
    (of_eq (formulaCode_rename w A z b Fin.castSucc) (under ha E))
    (of_eq (formulaCode_rename w B z b Fin.castSucc) (under hb E))
    (of_eq (binaryCode_rename 0 w A B C Fin.castSucc) (under hc E))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (under hd E))
    (Derives.conjR hE)
    (of_eq (implication_rename test w z b G A Fin.castSucc) (under pa E))
    (of_eq (implication_rename test w z b G B Fin.castSucc) (under pb E))
  exact of_eq (implication_rename test w z b G C Fin.castSucc).symm out

theorem join {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b G A B C : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (formulaCode w G z b)) (ha : Derives Γ (formulaCode w A z b))
    (hb : Derives Γ (formulaCode w B z b)) (hc : Derives Γ (binaryCode 0 w A B C))
    (pa : Derives Γ (implication test w z b G A)) (pb : Derives Γ (implication test w z b G B)) :
    Derives Γ (implication test w z b G C) := by
  have htC := Derives.impE (Derives.conjR (FormulaCodeKnownLogical.binary0_iff hZ w z b A B C hw hc))
    (Derives.conjI (Derives.conjR (FormulaCodeProperties.guards w A z b ha)) (Derives.conjI ha hb))
  have he := imp_exists hZ w z b B C hw hb htC
  let E := (Formula.mem (Fin.last m) w.castSucc).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 w.castSucc (SyntaxAtomSyntax.two B.castSucc C.castSucc) (Fin.last m) z.castSucc b.castSucc)
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) he
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have out := join_after_first (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc G.castSucc A.castSucc B.castSucc C.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E))
    (of_eq (formulaCode_rename w G z b Fin.castSucc) (under hg E))
    (of_eq (formulaCode_rename w A z b Fin.castSucc) (under ha E))
    (of_eq (formulaCode_rename w B z b Fin.castSucc) (under hb E))
    (of_eq (binaryCode_rename 0 w A B C Fin.castSucc) (under hc E))
    (Derives.conjR hE)
    (of_eq (implication_rename test w z b G A Fin.castSucc) (under pa E))
    (of_eq (implication_rename test w z b G B Fin.castSucc) (under pb E))
  exact of_eq (implication_rename test w z b G C Fin.castSucc).symm out

/-- The SIX actual original AND constructors: old-r-free global
Extra AND(Pre AND(H1 AND(H2 AND H4))), r-local H0 AND H3,
and their conjunction. No truth/proof of a leaf is an input. -/
def layoutData {m} (w z b Extra Pre : Fin m) (H v : Fin 6 → Fin m) : Formula m :=
  (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (H 2) (H 4)) (v 0) z b).conj ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (H 1) (v 0)) (v 1) z b).conj ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Pre (v 1)) (v 2) z b).conj ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Extra (v 2)) (v 3) z b).conj ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (H 0) (H 3)) (v 4) z b).conj ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (v 3) (v 4)) (v 5) z b))))))

private structure Leaves {m} (Γ : Context m) (w z b Extra Pre : Fin m) (H : Fin 6 → Fin m) : Prop where
  hw : Derives Γ (omega w)
  extra : Derives Γ (formulaCode w Extra z b)
  pre : Derives Γ (formulaCode w Pre z b)
  guards : ∀ i : Fin 5, Derives Γ (formulaCode w (H i.castSucc) z b)

private theorem Leaves.under {m} {Γ : Context m} {w z b Extra Pre : Fin m} {H : Fin 6 → Fin m}
    (h : Leaves Γ w z b Extra Pre H) (E : Formula (m+1)) :
    Leaves (Context.add E (Context.image Formula.raise Γ)) w.castSucc z.castSucc b.castSucc Extra.castSucc Pre.castSucc (fun i => (H i).castSucc) :=
  ⟨of_eq (omega_rename w Fin.castSucc) (SourceLogic.under h.hw E),
   of_eq (formulaCode_rename w Extra z b Fin.castSucc) (SourceLogic.under h.extra E),
   of_eq (formulaCode_rename w Pre z b Fin.castSucc) (SourceLogic.under h.pre E),
   fun i => of_eq (formulaCode_rename w (H i.castSucc) z b Fin.castSucc) (SourceLogic.under (h.guards i) E)⟩

theorem and_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (formulaCode w A z b)) (hb : Derives Γ (formulaCode w B z b)) :
    Derives Γ (FormulaCodeConstructSyntax.typedExists 2 5 w (SyntaxAtomSyntax.two A B) z b) :=
  FormulaCodeConstruct.exists_of_fiber 2 5 w (SyntaxAtomSyntax.two A B) z b
    (FormulaCodeConstructors.binary0 hZ w z b A B hw
      (Derives.conjI (Derives.conjR (FormulaCodeProperties.guards w A z b ha)) (Derives.conjI ha hb)))

end PPAC.Migration.ForcingProofContext
