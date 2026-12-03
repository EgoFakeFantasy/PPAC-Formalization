import PPAC.Migration.Internal.PureSyntaxAtomicComplete
import PPAC.Migration.Internal.OriginalUniversalBlock

/-! 全部内部绑定界／自由界量化的公式查询正确性及严格成员归纳前提。 -/
namespace PPAC.Migration.Internal.PureSyntaxFormulaInductionSyntax
open Source SourceAlgebra SourceLogic HornBinderSyntax OriginalUniversalBlock
open SyntaxRenameQuerySyntax (of_eq)

def correctAt {m} (w n b f : Fin m) : Formula m :=
  (PureSyntaxTrace.formula w b f n).iff (FormulaCodeSyntax.formulaCode w n b f)

derive_rename correctAt {m j} (w n b f) with ρ using
  [Formula.iff, Formula.rename, PureSyntaxTrace.formula_rename, FormulaCodeSyntax.formulaCode_rename]

def body {m} (w n : Fin m) : Formula (m+2) := correctAt (old 2 w) (old 2 n) (slot 2 0) (slot 2 1)
def correct {m} (w n : Fin m) : Formula m := allMany 2 (body w n)

theorem body_lift {m j} (w n : Fin m) (ρ : Fin m → Fin j) :
    (body w n).rename (lift 2 ρ) = body (ρ w) (ρ n) := by
  simp only [body, correctAt_rename, lift_old, lift_slot]

derive_rename correct {m j} (w n) with ρ using [allMany_rename, body_lift]

theorem correct_at {m} {Γ : Context m} (w n b f : Fin m) (hc : Derives Γ (correct w n)) :
    Derives Γ (correctAt w n b f) := by
  have hi := at_many 2 (body w n) (SyntaxAtomSyntax.two b f) hc
  exact of_eq (by simp only [body, correctAt_rename, assign_old, assign_slot]; rfl) hi

def allIH {m} (w n : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) n.castSucc).imp (correct w.castSucc (Fin.last m)))

derive_rename allIH {m j} (w n) with ρ using
  [Formula.rename, correct_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem allIH_at {m} {Γ : Context m} (w n t : Fin m)
    (hi : Derives Γ (allIH w n)) (ht : Derives Γ (.mem t n)) : Derives Γ (correct w t) := by
  have he : Derives Γ ((Formula.mem t n).imp (correct w t)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE t hi)
  exact .impE he ht

end PPAC.Migration.Internal.PureSyntaxFormulaInductionSyntax
