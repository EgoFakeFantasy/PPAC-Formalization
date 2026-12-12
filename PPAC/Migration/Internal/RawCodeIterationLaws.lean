import PPAC.Migration.Internal.RawCodeShift

/-! 任意原始外壳投影递归的实际零点和后继构造。 -/
namespace PPAC.Migration.Internal.RawCodeIterationLaws
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeProjectionSyntax RawCodeIterationTransport
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs RawCodeIterationLaws.zero_value {
theorem zero_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) : Derives Γ (iteration head w a z a) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  have hy := exists_value hZ head w a z hw hzW
  obtain_object [change] Y := iteration head w.castSucc a.castSucc z.castSucc (Fin.last m) from hy in Δ : Γ
  have hz1 : Derives Δ (empty z.castSucc) := by simpa only [Formula.raise, empty_rename] using under hz Y
  have hY : Derives Δ Y := .hyp (Or.inl rfl)
  have heq := RawCodeProjectionRecursion.iteration_zero head _ _ _ _ hz1 hY
  close_raised [iteration_rename] from value_subst head _ _ _ _ _ heq hY
}

end PPAC.Migration.Internal.RawCodeIterationLaws
