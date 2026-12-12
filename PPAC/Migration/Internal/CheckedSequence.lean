import PPAC.Migration.Internal.SequencePrefix

/-! 任意有限纯公式行测试的轨迹组合；非ZF/U专用检查器，不增加测试谓词公理。 -/
namespace PPAC.Migration.Internal.CheckedSequence
open Source SourceAlgebra SourceLogic GraphSyntax SequenceSyntax ReplacementPredicates

theorem rel_subst_left {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x z y : Fin m)
    (he : Derives Γ (.equal x z)) (hp : Derives Γ (rel p ρ x y)) : Derives Γ (rel p ρ z y) := by
  subst_object he in hp at_matrix (rel p (paramsUp ρ) (Fin.last m) y.castSucc) via [rel_rename, paramsUp]

theorem rel_subst_right {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x y z : Fin m)
    (he : Derives Γ (.equal y z)) (hp : Derives Γ (rel p ρ x y)) : Derives Γ (rel p ρ x z) := by
  subst_object he in hp at_matrix (rel p (paramsUp ρ) x.castSucc (Fin.last m)) via [rel_rename, paramsUp]
end PPAC.Migration.Internal.CheckedSequence
