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

def data {m} (w z b x y B sym E G : Fin m) : Formula m :=
  (formulaCode w B z b).conj ((SyntaxAtomSyntax.zeroScalar w sym).conj
    ((typedAt 3 2 w (SyntaxAtomSyntax.three sym x y) E z b).conj
      (typedAt 2 5 w (SyntaxAtomSyntax.two B E) G z b)))
derive_rename data {m l} (w z b x y B sym E G) with ρ using
  [Formula.rename, formulaCode_rename, SyntaxAtomSyntax.zeroScalar_rename, typedAt_rename,
   SyntaxAtomSyntax.three_map, SyntaxAtomSyntax.two_map]
def body {m} (w z b x y B : Fin m) : Formula (m+3) :=
  data (old 3 w) (old 3 z) (old 3 b) (old 3 x) (old 3 y) (old 3 B) (slot 3 0) (slot 3 1) (slot 3 2)
def background {m} (w z b x y B : Fin m) : Formula m := existsMany 3 (body w z b x y B)

def implication {m} (test : Formula 1) (w z b G M : Fin m) : Formula m := .ex
  ((SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two G.castSucc M.castSucc) (Fin.last m)).conj
    (proved test w.castSucc z.castSucc b.castSucc (Fin.last m)))
derive_rename implication {m l} (test : Formula 1) (w z b G M : Fin m) (ρ : Fin m → Fin l) by
  simp only [implication, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map,
    proved_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.InternalProofBackground
