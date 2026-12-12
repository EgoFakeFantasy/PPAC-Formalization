import PPAC.Migration.Internal.ProjectCompilerStateExistence

/-! The state contains exactly the rows characterized by the local compiler relation. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateMembership
open Source SourceAlgebra SourceLogic OmegaSyntax PairSyntax GraphSyntax GraphLogic PowerSetSyntax SyntaxTermSyntax ProjectCompilerLocalSyntax ProjectCompilerStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem no_junk {m} {Γ : Context m} (w c n h v p : Fin m)
    (hs : Derives Γ (state w c n h v)) (hp : Derives Γ (.mem p v)) :
    Derives Γ ((Formula.mem p c).conj (row w n h p)) := .impE (.conjL (state_at w c n h v p hs)) hp

use_formula_proofs SyntaxTypeStateMembership.local_of_edge [localType => localStep,
  localType_rename => localStep_rename, SyntaxTypeStateRows => ProjectCompilerStateRows]

use_formula_proofs SyntaxTypeStateMembership.edge_of_local [localType => localStep,
  localType_rename => localStep_rename, SyntaxFormulaLocal => ProjectCompilerLocal]

use_formula_proofs SyntaxTypeStateMembership.edge_iff [localType => localStep]
end PPAC.Migration.Internal.ProjectCompilerStateMembership
