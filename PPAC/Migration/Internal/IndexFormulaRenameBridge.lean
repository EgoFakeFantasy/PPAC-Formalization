import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.IndexFormulaRenameInduction
import PPAC.Migration.Internal.SyntaxRenameOutputInduction


/-! 任意内部公式码的双向索引重命名及独立程序对应；不要求标准源码或注入映射。 -/
namespace PPAC.Migration.Internal.IndexFormulaRenameBridge
open Source SourceAlgebra SourceLogic OmegaSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem output_subst {m} {Γ : Context m} (w I J a b c d n q v : Fin m)
    (he : Derives Γ (.equal q v)) (hq : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w I J a b c d n q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w I J a b c d n v) :=
  SyntaxRenameJudgmentSubst.subst_q w I J a b c d n q v he hq

theorem reverse {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w I J R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b c d))
    (hq : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w I J a b c d n q) := by
  have hSource := SyntaxMixedFormulaRecursive.source_type hZ w R S a b c d n q hw hq
  have hCodes := IndexTermImageEnvironment.source_codes w I J R S a b c d he
  have hx := SyntaxRenameOutputInduction.actual_exists hZ w I J a b c d n hw (.conjI hSource hCodes)
  obtain_zf hZ ⟨v, hv⟩ from hx lifting [w I J R S a b c d n q] keeping [hw, he, hq]
  have hStep := IndexFormulaRenameInduction.forward hZ w I J R S a b c d n v hw he hv
  have hEq := SyntaxMixedFormulaOutputInduction.unique hZ w R S a b c d n v q hw hStep hq
  close_raised [SyntaxRenameJudgmentSyntax.renamed_rename] from output_subst w I J a b c d n v q hEq hv

theorem rename_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w I J R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b c d)) :
    Derives Γ ((SyntaxRenameJudgmentSyntax.renamed w I J a b c d n q).iff
      (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q)) := by
  apply Derives.conjImpI
  · exact IndexFormulaRenameInduction.forward (ZFContext.add hZ _) w I J R S a b c d n q (add hw _) (add he _) (.hyp (Or.inl rfl))
  · exact reverse (ZFContext.add hZ _) w I J R S a b c d n q (add hw _) (add he _) (.hyp (Or.inl rfl))

theorem program_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w I J R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b c d)) :
    Derives Γ ((FormulaTransformExecutionSyntax.executed w R S a b c d n q).iff
      (SyntaxRenameJudgmentSyntax.renamed w I J a b c d n q)) := by
  have h := rename_iff hZ w I J R S a b c d n q hw he
  exact SyntaxTypeLocalTransfer.iff_trans
    (FormulaTransformRecursionCorrectness.execution_iff hZ w R S a b c d n q hw) (.conjI (.conjR h) (.conjL h))

end PPAC.Migration.Internal.IndexFormulaRenameBridge
