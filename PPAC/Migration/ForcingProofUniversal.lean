import PPAC.Migration.ForcingProofContext

/-! Pinned force_mono/ex: consume the SAME generated context and Curry body,
generate its actual first-free-slot abstraction internally, and feed the
existing guarded forall rule. Global weakening/abstraction matching is a
separate actual operation obligation; it is not inferred from the Global label.
No alternative proof kernel, syntax operation, recursor or induction. -/
namespace PPAC.Migration.ForcingProofUniversal
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open InternalProofBackground (implication implication_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- F is the ACTUAL Local -> Tail code from the SAME Curry execution;
J is produced by the EXISTING mode3 abstraction, not supplied as an answer. -/
def bodyData {m} (test : Formula 1) (w z b A B W Local Tail F J : Fin m) : Formula m :=
  (binaryCode 2 w Local Tail F).conj
    ((formulaCode w F z B).conj ((implication test w z B W F).conj
      ((SyntaxTopFormulaSyntax.abstracted w z b A B F J).conj (formulaCode w J A b))))

/-- Feed the ACTUAL newly generated body abstraction to the EXISTING full
guarded forall producer. The ONE remaining global abstraction is explicitly
an actual operation premise; this theorem does not establish its freshness. -/
theorem generalize_body {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B G W Local Tail F J : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (hGlobal : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G))
    (h : Derives Γ (bodyData test w z b A B W Local Tail F J)) :
    Derives Γ (InternalProofUniversal.guarded test w z b G J) := by
  have hp := Derives.conjL (.conjR (.conjR h))
  let E := (binaryCode 2 w.castSucc W.castSucc F.castSucc (Fin.last m)).conj
    (InternalProofConjunction.proved test w.castSucc z.castSucc B.castSucc (Fin.last m))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) hp
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hAbs := Derives.conjL (.conjR (.conjR (.conjR h)))
  have hi : Derives Δ (InternalProofUniversal.input test w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc
      G.castSucc W.castSucc F.castSucc J.castSucc (Fin.last m)) := .conjI
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (.conjI
      (of_eq (empty_rename z Fin.castSucc) (under hz E)) (.conjI
        (of_eq (formulaCode_rename w G z b Fin.castSucc) (under hG E)) (.conjI
          (of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G Fin.castSucc) (under hGlobal E)) (.conjI
            (of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B F J Fin.castSucc) (under hAbs E)) hE))))
  have ho := InternalProofUniversal.guarded_generalize (ZFContext.under hZ E) test
    w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc G.castSucc W.castSucc F.castSucc J.castSucc (Fin.last m) hi
  exact of_eq (InternalProofUniversal.guarded_rename test w z b G J Fin.castSucc).symm ho

end PPAC.Migration.ForcingProofUniversal
