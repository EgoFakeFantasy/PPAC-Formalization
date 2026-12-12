import PPAC.Migration.Internal.AtomicFieldCongruence
import PPAC.Migration.Internal.FormulaTransformProgramSyntax

/-! 实际项程序调用与旧原子判断对应；全部内部码／元数据保持对象变量。 -/
namespace PPAC.Migration.Internal.FormulaTransformAtomCorrectness
open Source SourceAlgebra SourceLogic OmegaSyntax FormulaCodeCongruence SyntaxTypeLocalTransfer
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem membership_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) :
    Derives Γ ((FormulaTransformAtomSyntax.membership w R S a b c d n q).iff (SyntaxMixedFormulaAtomSyntax.membership w R S a b c d n q)) := by
  have hZ' := HornBinderRules.zf_many 5 hZ
  have hw' := of_eq (omega_rename w (HornBinderSyntax.old 5)) (HornBinderRules.under_many 5 hw)
  have atTerms (x X : Fin (m+5)) := raised_coords% (TermTransformProgramCorrectness.checked_iff hZ') 5 (w R S a b c d) x X hw'
  exact AtomicFieldCongruence.pair 5 [_, _, _]
    (atTerms (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc) (atTerms (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+4)))

theorem equality_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) :
    Derives Γ ((FormulaTransformAtomSyntax.equality w R S a b c d n q).iff (SyntaxMixedFormulaAtomSyntax.equality w R S a b c d n q)) := by
  have hZ' := HornBinderRules.zf_many 4 hZ
  have hw' := of_eq (omega_rename w (HornBinderSyntax.old 4)) (HornBinderRules.under_many 4 hw)
  have atTerms (x X : Fin (m+4)) := raised_coords% (TermTransformProgramCorrectness.checked_iff hZ') 4 (w R S a b c d) x X hw'
  exact AtomicFieldCongruence.pair 4 [_, _]
    (atTerms (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc) (atTerms (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))

end PPAC.Migration.Internal.FormulaTransformAtomCorrectness
