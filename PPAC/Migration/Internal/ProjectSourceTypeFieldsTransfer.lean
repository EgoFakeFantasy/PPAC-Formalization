import PPAC.Migration.Internal.ProjectSourceTypeReadTransfer

/-! 保留原构造及严格子码界，仅把每个真实历史查询等价迁移为Typed。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeFieldsTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectSourceTypeRecursionSyntax SyntaxLogicalSyntax ProjectSourceTypeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem single_forward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool) (w c b f h x n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hg : Derives Γ (graph w c h n))
    (hd : Derives Γ (singleData tag advance w b f h x n)) : Derives Γ (singleFields tag advance w c b f x n) := by
  have hh := ProjectSourceTypeReadTransfer.check_iff hZ advance w c h n x b f hw hn (.conjL (.conjR hd)) hg
  exact .conjI (.conjL hd) (.conjI (.conjL (.conjR hd)) (.impE (.conjL hh) (.conjR (.conjR hd))))

theorem single_backward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool) (w c b f h x n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hg : Derives Γ (graph w c h n))
    (hd : Derives Γ (singleFields tag advance w c b f x n)) : Derives Γ (singleData tag advance w b f h x n) := by
  have hh := ProjectSourceTypeReadTransfer.check_iff hZ advance w c h n x b f hw hn (.conjL (.conjR hd)) hg
  exact .conjI (.conjL hd) (.conjI (.conjL (.conjR hd)) (.impE (.conjR hh) (.conjR (.conjR hd))))

use_formula_proofs SyntaxTypeFieldsTransfer.binary_forward [
  SyntaxTypeReadTransfer => ProjectSourceTypeReadTransfer]

use_formula_proofs SyntaxTypeFieldsTransfer.binary_backward [
  SyntaxTypeReadTransfer => ProjectSourceTypeReadTransfer]
end PPAC.Migration.Internal.ProjectSourceTypeFieldsTransfer
