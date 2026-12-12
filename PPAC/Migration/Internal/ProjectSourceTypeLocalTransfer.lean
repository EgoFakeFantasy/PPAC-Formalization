import PPAC.Migration.Internal.ProjectSourceTypeCaseTransfer

/-! 只用原源规则组合对象双条件；完整Project十二分支的历史读取迁移。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeLocalTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectSourceTypeRecursionSyntax ProjectSourceLocalSyntax ProjectSourceTypeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem iff_refl {m} {Γ : Context m} (p : Formula m) : Derives Γ (p.iff p) :=
  .conjI (.impI (.hyp (Or.inl rfl))) (.impI (.hyp (Or.inl rfl)))

theorem iff_trans {m} {Γ : Context m} {p q r : Formula m}
    (hp : Derives Γ (p.iff q)) (hq : Derives Γ (q.iff r)) : Derives Γ (p.iff r) :=
  SyntaxTypeLocalTransfer.iff_trans hp hq

theorem disj_congr {m} {Γ : Context m} {p p' q q' : Formula m}
    (hp : Derives Γ (p.iff p')) (hq : Derives Γ (q.iff q')) : Derives Γ ((p.disj q).iff (p'.disj q')) :=
  SyntaxTypeLocalTransfer.disj_congr hp hq

use_formula_proofs SyntaxTypeLocalTransfer.all_iff [
  SyntaxTypeCaseTransfer => ProjectSourceTypeCaseTransfer,
  SyntaxAtomSyntax => ProjectSourceAtomSyntax]
end PPAC.Migration.Internal.ProjectSourceTypeLocalTransfer
