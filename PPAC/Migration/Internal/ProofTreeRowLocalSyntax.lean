import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProofAllTableRenaming
import YesMetaZFC.Automation.ObjectProofTree

/-! 原rowCheck的纯关系条件：取得实际裸tag，tag=0时按原field0调用准确六类局部表。 -/
namespace PPAC.Migration.Internal.ProofTreeRowLocalSyntax
open Source SourceAlgebra SourceLogic

source_relation fieldCheck {m l} (test : Formula 1) (w row z : Fin m) via ρ :=
  ⟪∃ x, RawCodeFieldSyntax.field(w, row, z, x) ∧ ProofAllNodeSyntax.table(test, w, x)⟫
  using [RawCodeFieldSyntax.field_rename, ProofAllTableRenaming.table_rename]

source_relation atZero {m l} (test : Formula 1) (w row : Fin m) via ρ :=
  ⟪∃ x, OmegaSyntax.empty(x) ∧ fieldCheck(test, w, row, x)⟫

source_relation localCondition {m l} (test : Formula 1) (w row : Fin m) via ρ :=
  ⟪∃ x, PairingProjectionSyntax.step(true, true, w, row, x) ∧ (OmegaSyntax.empty(x) → atZero(test, w, row))⟫

end PPAC.Migration.Internal.ProofTreeRowLocalSyntax
