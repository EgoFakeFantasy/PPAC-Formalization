import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.ObtainObjects
import PPAC.Migration.Internal.HornLookupSoundSyntax

/-! 从原lookupHead真实矩阵取得实际Cons及零索引，逐字段对齐后返回原查找执行。 -/
namespace PPAC.Migration.Internal.HornLookupHeadSound
open Source SourceAlgebra SourceLogic OmegaSyntax HornLookupRowSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (lookupHead)

theorem matrix_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y r R : Fin m) (env : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (row w n i y r))
    (hn : Derives Γ (HornExprSyntax.environmentNat 2 w env)) (hm : Derives Γ (HornRuleSyntax.matrix lookupHead w r R env)) :
    Derives Γ (LookupTableExecutionSyntax.executed w n i y) := by
  have he := StructuralConsCore.exists_cons hZ w (env 0) (env 1) hw
    (HornExprSyntax.environmentNat_at w env hn 0) (HornExprSyntax.environmentNat_at w env hn 1)
  obtain_zf hZ ⟨N, hN⟩ from he lifting [w r R] keeping [hw, hn, hm, hr]
  have hC := Derives.conjR hN
  obtain_zf hZ ⟨Z, hZero⟩ from (Derives.conjL (.conjL hw))
    lifting [w r R N] keeping [hw, hn, hm, hr, hC]
  let fields := fun j => (env j).castSucc.castSucc
  have hCode := Derives.impE (.conjL
    (OriginalLookupRuleMatrix.head_matrix_iff hZ w N Z r R fields hw hn hC (.conjR hZero))) hm
  have hf := fields_equal hZ _ _ _ _ _ _ _ _ hw hr hCode
  have hC0 := HornExprStructural.cons_output_subst _ _ _ _ _ (eq_symm (.conjL hf)) hC
  have hC1 := StructuralListCodeFields.head_subst _ _ _ _ _ (eq_symm (.conjR (.conjR hf))) hC0
  have hi := SyntaxNumeralSyntax.output_subst 0 _ _ (eq_symm (.conjL (.conjR hf))) (.conjR hZero)
  have hy := mem_subst (eq_symm (.conjR (.conjR hf))) (HornExprSyntax.environmentNat_at _ _ hn 0)
  close_raised [LookupTableExecutionSyntax.executed_rename] from
    HornLookupExecution.zero hZ _ _ _ _ _ hw hy (HornExprSyntax.environmentNat_at _ _ hn 1) hC1 hi

theorem application_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y r R : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (row w n i y r))
    (ha : Derives Γ (HornApplicationSyntax.application lookupHead w r R)) : Derives Γ (LookupTableExecutionSyntax.executed w n i y) := by
  with_zf hZ as hZ2 : obtain_objects 2, B := HornApplicationSyntax.body lookupHead w r R from ha in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · B) with [hw => hw2, hr => hr2 : row_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := matrix_execution hZ2 _ _ _ _ _ _ (HornBinderSyntax.slot 2) hw2 hr2 (.conjL hB) (.conjR (.conjR hB))
  exact of_eq (LookupTableExecutionSyntax.executed_rename w n i y (HornBinderSyntax.old 2)).symm ho

end PPAC.Migration.Internal.HornLookupHeadSound
