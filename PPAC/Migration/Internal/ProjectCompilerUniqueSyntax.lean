import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectCompilerComplete

/-! The scalar-functionality property and its complete internal member induction hypothesis. -/
namespace PPAC.Migration.Internal.ProjectCompilerUniqueSyntax
open Source SourceAlgebra SourceLogic HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

def propertyBody {m} (w n : Fin m) : Formula (m+3) :=
  (ProjectCompilerCodeSyntax.compiled (old 3 w) (old 3 n) (slot 3 0) (slot 3 1)).imp
    ((ProjectCompilerCodeSyntax.compiled (old 3 w) (old 3 n) (slot 3 0) (slot 3 2)).imp
      (.equal (slot 3 1) (slot 3 2)))

def functional {m} (w n : Fin m) : Formula m := OriginalUniversalBlock.allMany 3 (propertyBody w n)

theorem propertyBody_lift {m j} (w n : Fin m) (σ : Fin m → Fin j) :
    (propertyBody w n).rename (lift 3 σ) = propertyBody (σ w) (σ n) := by
  simp only [propertyBody, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename, lift_old, lift_slot]

derive_rename functional {m j} (w n) with σ using [OriginalUniversalBlock.allMany_rename, propertyBody_lift]

theorem unique_at {m} {Γ : Context m} (w n b q r : Fin m) (hf : Derives Γ (functional w n))
    (hq : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b q))
    (hr : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b r)) : Derives Γ (.equal q r) := by
  have ha := OriginalUniversalBlock.at_many 3 (propertyBody w n) (SyntaxAtomSyntax.three b q r) hf
  have hi : Derives Γ ((ProjectCompilerCodeSyntax.compiled w n b q).imp
      ((ProjectCompilerCodeSyntax.compiled w n b r).imp (.equal q r))) :=
    of_eq (by simp only [propertyBody, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename, assign_old, assign_slot]; rfl) ha
  exact .impE (.impE hi hq) hr

source_relation allIH {m j} (w n : Fin m) via σ := ⟪∀ u, u ∈ n → functional(w, u)⟫

use_formula_proofs ProjectCompilerTypingSyntax.below_correct [below_correct => below_functional,
  correct => functional, hr => hi, correct_rename => functional_rename]

end PPAC.Migration.Internal.ProjectCompilerUniqueSyntax
