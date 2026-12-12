import PPAC.Migration.Internal.SyntaxMixedFormulaAtomicCases

namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomicSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

theorem term_source {m} {Γ : Context m} (w r s a b c d n q z1 : Fin m)
    (he : Derives Γ (.equal n z1)) (hp : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w r s a b c d n q)) :
    Derives Γ (SyntaxCodedMixedTermSyntax.substituted w r s a b c d z1 q) := by
  subst_object he in hp at_matrix
    (raised_coords% SyntaxCodedMixedTermSyntax.substituted 1 (w r s a b c d) (Fin.last m) q.castSucc) via [SyntaxCodedMixedTermSyntax.substituted_rename]

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomicSubst
