import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.Internal.NaturalMultiplicationLaws

/-! 用对象ω归纳证明0×n=0，覆盖全部内部自然数而非外部逐例计算。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationZero
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalMultiplicationSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def matrix : Formula 3 := product 0 1 2 1

theorem matrix_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = product (ρ 0) (ρ 1) x (ρ 1) := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, product_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

family_theorem base {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w z : Fin m)
    ⟪multiplicationRecursions [hAdd => hc]⟫ (hz : Derives Γ (empty z)) :
    Derives Γ (OmegaInductionSyntax.base matrix (Source.SetLanguage.args2 w z)) := by
  simp only [OmegaInductionSyntax.base, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  refine OmegaInduction.zero_case fun carry hx => ?_
  have frame := ArithmeticContext.add (ArithmeticContext.rename hA Fin.castSucc) (empty (Fin.last m))
  move_facts carry with [hc => hc' : closed_rename, hMul => hMul' : closed_rename, hw => hw' : omega_rename,
    hz => hz' : empty_rename]
  have hzW := OmegaStructureAlgebra.zero_member w.castSucc z.castSucc frame.base.extensionality hw' hz'
  exact NaturalMultiplicationLaws.zero_backward frame w.castSucc z.castSucc (Fin.last m) z.castSucc
    hc' hMul' hw' hzW hx hz'

family_theorem step {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w z : Fin m)
    ⟪multiplicationRecursions [hAdd => hc]⟫ (hz : Derives Γ (empty z)) :
    Derives Γ (OmegaInductionSyntax.step matrix (Source.SetLanguage.args2 w z) w) := by
  simp only [OmegaInductionSyntax.step, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  apply ArithmeticContext.successor_clause hA
  intro Δ frame carry member previous next
  move_facts carry with [hc => hc' : closed_rename, hMul => hMul' : closed_rename, hw => hw' : omega_rename,
    hz => hz' : empty_rename]
  have hzW := OmegaStructureAlgebra.zero_member w.castSucc.castSucc z.castSucc.castSucc frame.base.extensionality hw' hz'
  have hzsum := NaturalAdditionLaws.zero_value frame w.castSucc.castSucc z.castSucc.castSucc z.castSucc.castSucc hc' hw' hzW hz'
  exact NaturalMultiplicationLaws.successor_backward frame
    w.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) z.castSucc.castSucc z.castSucc.castSucc
    hc' hMul' hw' hzW
    member next previous hzsum

theorem all_left_zero {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hMul : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalMultiplicationStep.matrix).rename Fin.elim0))
    (hs : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (product w.castSucc z.castSucc (Fin.last m) z.castSucc))) := by
  have hi := OmegaInduction.induction_on_omega matrix (Source.SetLanguage.args2 w z) w hs hw (base hA w z hc hMul hw hz) (step hA w z hc hMul hw hz)
  simpa only [OmegaInductionSyntax.holds, matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second] using hi
end PPAC.Migration.Internal.NaturalMultiplicationZero
