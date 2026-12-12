import PPAC.Migration.Internal.IndexTermImageCodeFields

/-! 实际变量项像环境下，成员／等词指令与原索引重命名原子判断全内部对应。 -/
namespace PPAC.Migration.Internal.IndexTermAtomTransport
open Source SourceAlgebra SourceLogic OmegaSyntax IndexTermRenameTransportSyntax FormulaCodeCongruence SyntaxTypeLocalTransfer
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem membership_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s f g a b c d R S n q : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (realization w r s f g a b c d R S)) :
    Derives Γ ((FormulaTransformAtomSyntax.membership w R S a b c d n q).iff (SyntaxRenameAtomSyntax.membership w r s a b c d n q)) := by
  have hZ' := HornBinderRules.zf_many 5 hZ
  have hw' := of_eq (omega_rename w (HornBinderSyntax.old 5)) (HornBinderRules.under_many 5 hw)
  have he' := of_eq (realization_rename w r s f g a b c d R S (HornBinderSyntax.old 5)) (HornBinderRules.under_many 5 he)
  have atTerms (x X : Fin (m+5)) := raised_coords% (IndexTermRenameTransport.program_iff hZ') 5 (w r s f g a b c d R S) x X hw' he'
  exact AtomicFieldCongruence.pair 5 [_, _, _]
    (atTerms (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc) (atTerms (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+4)))

theorem equality_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s f g a b c d R S n q : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (realization w r s f g a b c d R S)) :
    Derives Γ ((FormulaTransformAtomSyntax.equality w R S a b c d n q).iff (SyntaxRenameAtomSyntax.equality w r s a b c d n q)) := by
  have hZ' := HornBinderRules.zf_many 4 hZ
  have hw' := of_eq (omega_rename w (HornBinderSyntax.old 4)) (HornBinderRules.under_many 4 hw)
  have he' := of_eq (realization_rename w r s f g a b c d R S (HornBinderSyntax.old 4)) (HornBinderRules.under_many 4 he)
  have atTerms (x X : Fin (m+4)) := raised_coords% (IndexTermRenameTransport.program_iff hZ') 4 (w r s f g a b c d R S) x X hw' he'
  exact AtomicFieldCongruence.pair 4 [_, _]
    (atTerms (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc) (atTerms (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))

end PPAC.Migration.Internal.IndexTermAtomTransport
