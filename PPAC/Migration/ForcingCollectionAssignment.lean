import PPAC.Migration.ForcingCollectionFields
import PPAC.Migration.Internal.TypedArgumentListConstruction
import PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction

/-! The two Collection holes contain the same ordered pair of names. The
second hole also binds the image name between that pair and the source set. -/
namespace PPAC.Migration.ForcingCollectionAssignment
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open StructuralListSyntax (consCode consCode_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- The two actual schema renamings act on a single compiled Project body. -/
def matrices {m} (w count z raw first second : Fin m) (scopes : Fin 4 → Fin m)
    (source : Fin m) (left right : Fin 3 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled w raw (scopes 1) source).conj
    ((formulaCode w source (scopes 1) z).conj
      ((SchemaIndexRenameSystem.system 1 w count z scopes (left 0) (left 1) (left 2)).conj
        ((SyntaxRenameJudgmentSyntax.renamed w (left 1) (left 2) (scopes 1) z (scopes 2) z source first).conj
          ((SchemaIndexRenameSystem.system 2 w count z scopes (right 0) (right 1) (right 2)).conj
            (SyntaxRenameJudgmentSyntax.renamed w (right 1) (right 2) (scopes 1) z (scopes 3) z source second)))))

open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)


end PPAC.Migration.ForcingCollectionAssignment
