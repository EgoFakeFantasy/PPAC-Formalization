import PPAC.Migration.ForcingCollectionGround

namespace PPAC.Migration.ForcingCollectionGround
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open ForcingFilterAssignment
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

open InternalProofBackground (implication implication_rename)

end PPAC.Migration.ForcingCollectionGround
