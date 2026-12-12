import PPAC.Migration.InternalProofTemplates
import PPAC.Migration.Internal.FormulaCodeConstructors

/-! A canonical common background B ∧ (x∈y), built by existing original
constructors. It depends only on B/x/y/scopes, not on the current formula.
Original rule13 produces actual internal proofs of its member projection;
neither the background nor the member proposition is assumed proved/true. -/
namespace PPAC.Migration.InternalProofBackground
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open FormulaCodeConstructSyntax (typedAt typedAt_rename)
open InternalProofConjunction (proved proved_rename)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation data {m l} (w z b x y B sym E G : Fin m) via ρ :=
  (formulaCode w B z b).conj ((SyntaxAtomSyntax.zeroScalar w sym).conj
    ((typedAt 3 2 w (SyntaxAtomSyntax.three sym x y) E z b).conj
      (typedAt 2 5 w (SyntaxAtomSyntax.two B E) G z b)))
  naturality_by simp only [data, Formula.rename, formulaCode_rename, SyntaxAtomSyntax.zeroScalar_rename, typedAt_rename, SyntaxAtomSyntax.three_map, SyntaxAtomSyntax.two_map]
def body {m} (w z b x y B : Fin m) : Formula (m+3) :=
  data (old 3 w) (old 3 z) (old 3 b) (old 3 x) (old 3 y) (old 3 B) (slot 3 0) (slot 3 1) (slot 3 2)
def background {m} (w z b x y B : Fin m) : Formula m := existsMany 3 (body w z b x y B)

source_relation implication {m l} (test : Formula 1) (w z b G M : Fin m) via ρ := .ex
  ((SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc M.castSucc) (Fin.last m)).conj
    (proved test w.castSucc z.castSucc b.castSucc (Fin.last m)))
  naturality_by simp only [implication, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, proved_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Introduce the coded implication with an actual original proof at that code. -/
theorem implication_of_proved {m} {Γ : Context m} {test : Formula 1} {w z b A B I : Fin m}
    (hI : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w A B I)) (hp : Derives Γ (proved test w z b I)) :
    Derives Γ (implication test w z b A B) := by
  apply Derives.exI I
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI hI hp : Derives Γ ((SyntaxLogicalSyntax.binaryCode 2 w A B I).conj (proved test w z b I)))

/-- The constructor's two operand roots and the existing source formula codes
    supply the complete premises for a typed implication code. -/
theorem implication_code_exists {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b A B : Fin m) (hw : Derives Γ (omega w))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b)) :
    Derives Γ (FormulaCodeConstructSyntax.typedExists 2 7 w (SyntaxAtomSyntax.two A B) z b) :=
  FormulaCodeConstruct.exists_of_fiber 2 7 w (SyntaxAtomSyntax.two A B) z b
    (FormulaCodeConstructors.binary2 zf w z b A B hw (.conjI (.conjR (FormulaCodeProperties.guards w A z b hA)) (.conjI hA hB)))

/-- Expose the two operands of an internally constructed code before moving
    it under subsequent witnesses. The code itself is still existential. -/
theorem implication_witness {m} {Γ : Context m} {w z b A B : Fin m} (hZ : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (formulaCode w A z b)) (hb : Derives Γ (formulaCode w B z b)) :
    Derives Γ (.ex ((Formula.mem (Fin.last m) w.castSucc).conj
      ((SyntaxLogicalSyntax.binaryCode 2 w.castSucc A.castSucc B.castSucc (Fin.last m)).conj
        (formulaCode w.castSucc (Fin.last m) z.castSucc b.castSucc)))) :=
  of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map] <;> rfl)
    (InternalProofBackground.implication_code_exists hZ w z b A B hw ha hb)

end PPAC.Migration.InternalProofBackground
