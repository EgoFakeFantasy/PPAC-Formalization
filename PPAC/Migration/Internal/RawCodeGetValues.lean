import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.RawCodeGetSyntax

/-! 全内部自然索引的实际原get值存在、ω值域及全候选唯一性；种子可为任意内部集合。 -/
namespace PPAC.Migration.Internal.RawCodeGetValues
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeProjectionSyntax RawCodeGetSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs RawCodeGetValues.exists_value {
theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) : Derives Γ (existsGet w n i) := by
  have ht := RawCodeIterationTransport.exists_value hZ false w n i hw hi
  with_zf hZ as hZ1 : obtain_object [change] T := iteration false w.castSucc n.castSucc i.castSucc (Fin.last m) from ht in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw T
  have hy := RawCodeProjection.exists_step true w.castSucc (Fin.last m) hw1
  with_zf hZ1 as hZ2 : obtain_object [change] Y := step true w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) from hy in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw1 Y
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  carry_facts Δ via (under · Y) with [hT ⇒ hT2 normalize [T, Formula.raise, iteration_rename]]
  have hY : Derives Δ Y := .hyp (Or.inl rfl)
  have hnat := RawCodeProjection.range_point hZ2 true _ _ _ hw2 hY
  have hf := intro_get _ _ _ _ _ hT2 hY
  close_raised [existsGet_rename] from intro_exists _ _ _ _ hnat hf
}
end PPAC.Migration.Internal.RawCodeGetValues
