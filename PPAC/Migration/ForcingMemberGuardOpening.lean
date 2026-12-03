import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingMemberGuard


/-! The same actual original member guard, lifted opening and native
InstantiateTop result give the literal membership of P in the ACTUAL original
P-slot opening field. No guard truth or proof is assumed or concluded. -/
namespace PPAC.Migration.ForcingMemberGuardOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation result {m l} (w P V Z : Fin m) via ρ :=
  ⟪∃ x, SyntaxAtomSyntax.zeroScalar(w, x) ∧ SyntaxAtomSyntax.memberCode(w, x, P, V, Z)⟫
end PPAC.Migration.ForcingMemberGuardOpening
