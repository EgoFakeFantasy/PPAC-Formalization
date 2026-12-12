import PPAC.Migration.Internal.ProjectSourceTypeStateExistence

/-! 实际状态的逐对成员精确双条件；排除杂项、非法上下文和非自然输入。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeStateMembership
open Source SourceAlgebra SourceLogic OmegaSyntax PairSyntax GraphSyntax GraphLogic PowerSetSyntax SyntaxTermSyntax ProjectSourceLocalSyntax ProjectSourceTypeStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem no_junk {m} {Γ : Context m} (w c n h v p : Fin m)
    (hs : Derives Γ (state w c n h v)) (hp : Derives Γ (.mem p v)) :
    Derives Γ ((Formula.mem p c).conj (row w n h p)) := .impE (.conjL (state_at w c n h v p hs)) hp

use_formula_proofs SyntaxTypeStateMembership.local_of_edge [
  SyntaxTypeStateRows => ProjectSourceTypeStateRows]

use_formula_proofs SyntaxTypeStateMembership.edge_of_local [
  SyntaxFormulaLocal => ProjectSourceLocal]

use_formula_proofs SyntaxTypeStateMembership.edge_iff []
end PPAC.Migration.Internal.ProjectSourceTypeStateMembership
