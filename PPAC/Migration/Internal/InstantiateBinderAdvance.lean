import PPAC.Migration.Internal.AbstractBinderAdvance
import PPAC.Migration.Internal.InstantiateBinderReadAtLift

/-! mode2真实advanced历史与深度后继子运行；源／目标后继界分别实际构造，所有像表EX消去。 -/
namespace PPAC.Migration.Internal.InstantiateBinderAdvance
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix
attribute [local irreducible] InstantiateOperationFrameSyntax.frame InstantiateUniformInductionSyntax.allFramesIH

use_formula_proofs AbstractBinderAdvance.modeProgram [
  abstractQuantifierHistory => instantiationQuantifierHistory,
  AbstractOperationFrameSyntax => InstantiateOperationFrameSyntax,
  AbstractUniformInductionSyntax => InstantiateUniformInductionSyntax,
  AbstractBinderReadAtLift => InstantiateBinderReadAtLift]

end PPAC.Migration.Internal.InstantiateBinderAdvance
