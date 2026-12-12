import PPAC.Migration.Internal.ProjectSourceTypeRecursiveSyntax

/-! 在严格子码处把真实Read迁移为Typed，包括所有内部后继bound见证。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeReadTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax OrdinalSyntax ProjectSourceTypeRecursionSyntax SyntaxContextReadSyntax ProjectSourceTypeJudgmentSyntax ProjectSourceTypeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem plain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c h n x b f : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hx : Derives Γ (.mem x n))
    (hg : Derives Γ (graph w c h n)) : Derives Γ ((read h x b f).iff (typed w c x b f)) :=
  ProjectSourceTypeJudgment.read_iff hZ w c h n x b f (NaturalOrderBasic.ordinal hZ w n hw hn) hx
    (StructuralListTraceOrder.member_member hZ w x n hw hn hx) hg

use_formula_proofs SyntaxTypeReadTransfer.advanced [
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax]

use_formula_proofs SyntaxTypeReadTransfer.check_iff []
end PPAC.Migration.Internal.ProjectSourceTypeReadTransfer
