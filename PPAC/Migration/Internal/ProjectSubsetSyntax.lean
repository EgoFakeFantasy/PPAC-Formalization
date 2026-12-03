import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectBoundShiftExistence

/-! Actual pure-code template for the original Project subset atom. -/
namespace PPAC.Migration.Internal.ProjectSubsetSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation matrix {m l} (w b z x y q : Fin m) (env : Fin 8 → Fin m) via ρ :=
  ⟪successor(env @ 0, b) ∧ ProjectBoundShiftSyntax.shifted(w, x, env @ 1)
    ∧ ProjectBoundShiftSyntax.shifted(w, y, env @ 2) ∧ SyntaxVariableSyntax.code(true, w, z, env @ 3)
    ∧ SyntaxAtomSyntax.zeroScalar(w, env @ 4)
    ∧ SyntaxAtomSyntax.memberCode(w, env @ 4, env @ 3, env @ 1, env @ 5)
    ∧ SyntaxAtomSyntax.memberCode(w, env @ 4, env @ 3, env @ 2, env @ 6)
    ∧ SyntaxLogicalSyntax.binaryCode(2, w, env @ 5, env @ 6, env @ 7)
    ∧ SyntaxLogicalSyntax.singleCode(9, w, env @ 7, q)⟫

def body {m} (w b z x y q : Fin m) : Formula (m+8) :=
  matrix (old 8 w) (old 8 b) (old 8 z) (old 8 x) (old 8 y) (old 8 q) (slot 8)

def expanded {m} (w b z x y q : Fin m) : Formula m := existsMany 8 (body w b z x y q)

def existsOutput {m} (w b z x y : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj (expanded w.castSucc b.castSucc z.castSucc x.castSucc y.castSucc (Fin.last m)))

theorem body_lift {m l} (w b z x y q : Fin m) (ρ : Fin m → Fin l) :
    (body w b z x y q).rename (lift 8 ρ) = body (ρ w) (ρ b) (ρ z) (ρ x) (ρ y) (ρ q) := by
  simp only [body, matrix_rename, lift_old, lift_slot]

derive_rename expanded {m l} (w b z x y q) with ρ using [existsMany_rename, body_lift]

derive_rename existsOutput {m l} (w b z x y) with ρ using
  [Formula.rename, expanded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_expanded {m} {Γ : Context m} (w b z x y q : Fin m) (env : Fin 8 → Fin m)
    (hm : Derives Γ (matrix w b z x y q env)) : Derives Γ (expanded w b z x y q) := by
  apply HornBinderRules.intro_many 8 (body w b z x y q) env
  exact of_eq (by simp only [body, matrix_rename, assign_old, assign_slot]) hm

theorem intro_exists {m} {Γ : Context m} (w b z x y q : Fin m) (hq : Derives Γ (.mem q w))
    (he : Derives Γ (expanded w b z x y q)) : Derives Γ (existsOutput w b z x y) := by
  apply Derives.exI q
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, expanded_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hq he)

end PPAC.Migration.Internal.ProjectSubsetSyntax
