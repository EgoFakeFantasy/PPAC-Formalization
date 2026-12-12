import PPAC.Migration.Internal.GodelUnpairStep

/-! 编码值上的对象ω归纳给出全部内部自然码的实际解码。 -/
namespace PPAC.Migration.Internal.GodelUnpairExistence
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic GodelUnpairSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem zero_preimage {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) : Derives Γ (preimage w z) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  exact intro_preimage w z z z hzW hzW (GodelUnpairTransitions.zero_code hZ w z hw hz)

theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (OmegaInductionSyntax.base GodelUnpairSyntax.matrix (fun _ : Fin 1 => w)) := by
  simp only [OmegaInductionSyntax.base, GodelUnpairSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hw => hw1 : omega_rename]
  exact zero_preimage (ZFContext.under hZ _) _ _ hw1 zero

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (OmegaInductionSyntax.step GodelUnpairSyntax.matrix (fun _ : Fin 1 => w) w) := by
  simp only [OmegaInductionSyntax.step, GodelUnpairSyntax.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2 : omega_rename]
  exact GodelUnpairStep.successor_preimage frame _ _ _
    hw2 previous next

theorem preimage_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w p : Fin m)
    (hw : Derives Γ (omega w)) (hp : Derives Γ (.mem p w)) : Derives Γ (preimage w p) := by
  simpa only [GodelUnpairSyntax.matrix_pred] using
    ZFArithmetic.induction_at hZ hw (base hZ w hw) (step hZ w hw) hp
end PPAC.Migration.Internal.GodelUnpairExistence
