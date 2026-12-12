import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.ObtainObjects
import PPAC.Migration.Internal.HornLookupHeadSound

/-! 原lookupTail真实矩阵取得实际Cons/后继/子行；tail严格界下调用对象归纳假设。 -/
namespace PPAC.Migration.Internal.HornLookupTailSound
open Source SourceAlgebra SourceLogic OmegaSyntax HornLookupRowSyntax HornLookupSoundSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (lookupTail)

theorem matrix_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y r R : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (row w n i y r)) (he : Derives Γ (earlier w R n))
    (hn : Derives Γ (HornExprSyntax.environmentNat 4 w env)) (hm : Derives Γ (HornRuleSyntax.matrix lookupTail w r R env)) :
    Derives Γ (LookupTableExecutionSyntax.executed w n i y) := by
  have hc := StructuralConsCore.exists_cons hZ w (env 0) (env 1) hw
    (HornExprSyntax.environmentNat_at w env hn 0) (HornExprSyntax.environmentNat_at w env hn 1)
  obtain_zf hZ ⟨N, hN⟩ from hc lifting [w r R] keeping [hw, hn, hm, hr, he]
  let env := Fin.castSucc ∘ env
  have hC := Derives.conjR hN
  have ha := (ZFContext.arithmetic hZ).base
  obtain_zf hZ ⟨S, hS⟩ from (InsertExistence.exists_insert (env 2) (env 2) ha.pairing ha.union)
    lifting [w r R N] keeping [hw, hn, hm, hr, he, hC]
  let env := Fin.castSucc ∘ env
  have hCode := Derives.impE (.conjL
    (OriginalLookupRuleMatrix.tail_matrix_iff hZ w N S r R env hw hn hC hS)) hm
  have hf := fields_equal hZ _ _ _ _ _ _ _ _ hw hr (.conjL hCode)
  have hC0 := HornExprStructural.cons_output_subst _ _ _ _ _ (eq_symm (.conjL hf)) hC
  have hs0 := successor_output_subst _ _ _ (.conjL (.conjR hf)) hS
  have hy := Derives.conjR (.conjR hf)
  obtain_zf hZ ⟨K, hK⟩ from (Derives.conjR hCode) lifting [] keeping [hw, hn, he, hC0, hs0, hy]
  have hTail := Derives.conjR (StructuralConsCore.components hZ _ _ _ _ hw
    (HornExprSyntax.environmentNat_at _ _ hn 0) (HornExprSyntax.environmentNat_at _ _ hn 1) hC0)
  have hChild := earlier_at _ _ _ _ _ _ K he (HornExprSyntax.environmentNat_at _ _ hn 1) hTail (.conjL hK) (.conjR hK)
  have hChild1 := execution_value_subst _ _ _ _ _ (eq_symm hy) hChild
  have hyW := mem_subst (eq_symm hy) (HornExprSyntax.environmentNat_at _ _ hn 3)
  close_raised [LookupTableExecutionSyntax.executed_rename] from HornLookupExecution.successor hZ _ _ _ _ _ _ _ hw
    (HornExprSyntax.environmentNat_at _ _ hn 0) (HornExprSyntax.environmentNat_at _ _ hn 1)
    (HornExprSyntax.environmentNat_at _ _ hn 2) hyW hC0 hs0 hChild1

theorem application_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y r R : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (row w n i y r)) (he : Derives Γ (earlier w R n))
    (ha : Derives Γ (HornApplicationSyntax.application lookupTail w r R)) : Derives Γ (LookupTableExecutionSyntax.executed w n i y) := by
  with_zf hZ as hZ4 : obtain_objects 4, B := HornApplicationSyntax.body lookupTail w r R from ha in Δ : Γ
  move_facts (HornBinderRules.under_body 4 · B) with [hw => hw4, hr => hr4 : row_rename, he => he4 : earlier_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := matrix_execution hZ4 _ _ _ _ _ _ (HornBinderSyntax.slot 4) hw4 hr4 he4 (.conjL hB) (.conjR (.conjR hB))
  exact of_eq (LookupTableExecutionSyntax.executed_rename w n i y (HornBinderSyntax.old 4)).symm ho

end PPAC.Migration.Internal.HornLookupTailSound
