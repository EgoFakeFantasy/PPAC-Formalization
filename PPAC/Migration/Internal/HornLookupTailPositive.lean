import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.HornLookupHeadPositive

/-! 规范轨迹中的实际子行把后继执行送入真实lookupTail应用与完整原表。 -/
namespace PPAC.Migration.Internal.HornLookupTailPositive
open Source SourceAlgebra SourceLogic OmegaSyntax HornLookupRowSyntax HornLookupPositiveSyntax
open HornLookupTraceValueSyntax (value)

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R n i y r : Fin m)
    (hw : Derives Γ (omega w)) (hv : Derives Γ (value w R)) (hr : Derives Γ (row w n i y r))
    (hc : Derives Γ (LookupTableRecursiveSyntax.successorCase w n i y)) : Derives Γ (HornStepSyntax.originalStep w r R) := by
  obtain_zf hZ ⟨t j, hA⟩ from hc lifting [w y] keeping [hw, hv, hr]
  read_conjunction hA as ⟨_, ⟨hj, hs⟩, he⟩
  obtain_zf hZ ⟨h, hH⟩ from (Derives.conjL hA) lifting [w y t j] keeping [hw, hv, hr, hj, hs, he]
  have hy := Derives.conjR (.conjR (naturals hZ _ _ _ _ _ hw hr))
  read_conjunction hH as ⟨⟨ht, hh⟩, hC⟩
  obtain_zf hZ ⟨F, hF⟩ from (exists_row hZ w t j y hw ht hj hy)
    lifting [h t j y] keeping [hw, hv, hr, hh, ht, hj, hy, hs, he, hC]
  have hm := HornLookupTraceValue.successful_member hZ _ _ _ _ _ F hw hv (.conjR hF) he
  have hNat := env4_natural _ _ _ _ _ hh ht hj hy
  have hChild := intro_child_member _ _ F (env4 h t j y) (.conjR hF) hm
  have hM := Derives.impE (.conjR (OriginalLookupRuleMatrix.tail_matrix_iff hZ _ _ _ _ _ _ hw hNat hC hs))
    (.conjI hr hChild)
  have ha := HornApplicationRules.lookup_tail_intro hZ _ _ _ _ hw hNat hM
  close_raised [HornStepSyntax.originalStep_rename] from OriginalLookupDispatch.lookup_intro _ _ _ (.disjR ha)

end PPAC.Migration.Internal.HornLookupTailPositive
