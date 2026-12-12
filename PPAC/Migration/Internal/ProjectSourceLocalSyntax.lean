import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.ProjectSourceAtoms


/-! 原子四分支及七种原逻辑构造的完整局部判据；查询保持真实内部上下文。 -/
namespace PPAC.Migration.Internal.ProjectSourceLocalSyntax
open Source SourceAlgebra SourceLogic SyntaxTermSyntax SyntaxAtomSyntax SyntaxLogicalSyntax

source_relation localType {m k} (w b f h n : Fin m) via r :=
  ⟪ProjectSourceAtomSyntax.atomic(w, b, f, n) ∨ negation(w, b, f, h, n) ∨ binary(0, w, b, f, h, n)
    ∨ binary(1, w, b, f, h, n) ∨ binary(2, w, b, f, h, n) ∨ binary(3, w, b, f, h, n)
    ∨ quantified(true, w, b, f, h, n) ∨ quantified(false, w, b, f, h, n)⟫
  using [negation, quantified, ProjectSourceAtomSyntax.atomic_rename, single_rename, binary_rename]

theorem subst_bound {m} {Γ : Context m} (w b k f h n : Fin m)
    (he : Derives Γ (.equal b k)) (ht : Derives Γ (localType w b f h n)) : Derives Γ (localType w k f h n) := by
  subst_object he in ht at_matrix
    (localType w.castSucc (Fin.last m) f.castSucc h.castSucc n.castSucc) via [localType_rename]

theorem subst_free {m} {Γ : Context m} (w b f k h n : Fin m)
    (he : Derives Γ (.equal f k)) (ht : Derives Γ (localType w b f h n)) : Derives Γ (localType w b k h n) := by
  subst_object he in ht at_matrix
    (localType w.castSucc b.castSucc (Fin.last m) h.castSucc n.castSucc) via [localType_rename]
end PPAC.Migration.Internal.ProjectSourceLocalSyntax
