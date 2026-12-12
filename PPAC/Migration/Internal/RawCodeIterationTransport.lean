import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.RawCodeProjectionRecursion

/-! 真实投影递归的存在唯一与对象等词替换；不从Prop抽取宿主数据。 -/
namespace PPAC.Migration.Internal.RawCodeIterationTransport
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeProjectionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def existsIteration {m} (head : Bool) (w a r : Fin m) : Formula m :=
  NaturalEvaluationSyntax.existsValue (matrix head) (params w) w a r

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a r : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) : Derives Γ (existsIteration head w a r) := by
  have hA := ZFContext.arithmetic hZ
  exact NaturalEvaluationExistence.at_natural (matrix head) (params w) w a r hw hr
    (OmegaOrdinals.elements w hA.base.foundation hA.ordinalSeparation hw)
    (RawCodeProjectionRecursion.actual_recursors hZ head w a hw)

theorem step_input_subst {m} {Γ : Context m} (head : Bool) (w x z y : Fin m)
    (he : Derives Γ (.equal x z)) (hy : Derives Γ (step head w x y)) : Derives Γ (step head w z y) := by
  subst_object he in hy at_matrix (step head w.castSucc (Fin.last m) y.castSucc) via [step_rename]

use_formula_proofs RawCodeProjectionSyntax.output_subst [output_subst => step_output_subst]

object_subst_rule value_subst (head : Bool) for iteration (head) [w a r y] along y => z using he hy
end PPAC.Migration.Internal.RawCodeIterationTransport
