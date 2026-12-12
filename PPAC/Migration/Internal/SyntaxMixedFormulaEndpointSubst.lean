import PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction

/-! 子判断的目标字段替换，保持实际映射码、完整图及两端作用域。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaEndpointSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

theorem term_target {m} {Γ : Context m}  (w r s a b c d n q q1 : Fin m)
    (he : Derives Γ (.equal q q1)) (hp : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w r s a b c d n q)) : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w r s a b c d n q1) := by
  subst_object he in hp at_matrix
    (raised_coords% SyntaxCodedMixedTermSyntax.substituted 1 (w r s a b c d n) (Fin.last m)) via [SyntaxCodedMixedTermSyntax.substituted_rename]

theorem check_target {m} {Γ : Context m} (advance : Bool) (w x r s a b c d q q1 : Fin m)
    (he : Derives Γ (.equal q q1)) (hp : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.check advance w x r s a b c d q)) : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.check advance w x r s a b c d q1) := by
  subst_object he in hp at_matrix
    (raised_coords% (SyntaxMixedFormulaRecursiveSyntax.check advance) 1 (w x r s a b c d) (Fin.last m)) via [SyntaxMixedFormulaRecursiveSyntax.check_rename]

end PPAC.Migration.Internal.SyntaxMixedFormulaEndpointSubst
