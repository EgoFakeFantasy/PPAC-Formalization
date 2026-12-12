import PPAC.Migration.Internal.SyntaxRenameNullary

/-! 固定纯公式中实际项源码、原子字段和解码图参数的对象等词替换。 -/
namespace PPAC.Migration.Internal.SyntaxRenameAtomicSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

theorem term_source {m} {Γ : Context m} (w r s a b c d n q z1 : Fin m)
    (he : Derives Γ (.equal n z1)) (hp : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d n q)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d z1 q) := by
  subst_object he in hp at_matrix
    (raised_coords% SyntaxRenameTermSyntax.renamed 1 (w r s a b c d) (Fin.last m) q.castSucc) via [SyntaxRenameTermSyntax.renamed_rename]

object_subst_rule equal_x for SyntaxAtomSyntax.equalCode () [w x y n] along x => z1 using he hp

object_subst_rule equal_y for SyntaxAtomSyntax.equalCode () [w x y n] along y => z1 using he hp

object_subst_rule member_x for SyntaxAtomSyntax.memberCode () [w z x y n] along x => z1 using he hp

object_subst_rule member_y for SyntaxAtomSyntax.memberCode () [w z x y n] along y => z1 using he hp

theorem cases_r {m} {Γ : Context m} (w R S r s a b c d n q z1 : Fin m)
    (he : Derives Γ (.equal r z1)) (hp : Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q)) :
    Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S z1 s a b c d n q) := by
  let P := SyntaxRenameRecursiveSyntax.cases w.castSucc R.castSucc S.castSucc (Fin.last m) s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc q.castSucc
  have e0 : P.instantiate r = SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q := by
    simp only [P, Formula.instantiate, SyntaxRenameRecursiveSyntax.cases_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have e1 : P.instantiate z1 = SyntaxRenameRecursiveSyntax.cases w R S z1 s a b c d n q := by
    simp only [P, Formula.instantiate, SyntaxRenameRecursiveSyntax.cases_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq e1 (Derives.eqSubst P he (of_eq e0.symm hp))

theorem cases_s {m} {Γ : Context m} (w R S r s a b c d n q z1 : Fin m)
    (he : Derives Γ (.equal s z1)) (hp : Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q)) :
    Derives Γ (SyntaxRenameRecursiveSyntax.cases w R S r z1 a b c d n q) := by
  let P := SyntaxRenameRecursiveSyntax.cases w.castSucc R.castSucc S.castSucc r.castSucc (Fin.last m) a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc q.castSucc
  have e0 : P.instantiate s = SyntaxRenameRecursiveSyntax.cases w R S r s a b c d n q := by
    simp only [P, Formula.instantiate, SyntaxRenameRecursiveSyntax.cases_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have e1 : P.instantiate z1 = SyntaxRenameRecursiveSyntax.cases w R S r z1 a b c d n q := by
    simp only [P, Formula.instantiate, SyntaxRenameRecursiveSyntax.cases_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq e1 (Derives.eqSubst P he (of_eq e0.symm hp))

end PPAC.Migration.Internal.SyntaxRenameAtomicSubst
