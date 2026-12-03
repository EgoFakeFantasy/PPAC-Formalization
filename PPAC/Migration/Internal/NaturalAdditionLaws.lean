import PPAC.Migration.Internal.NaturalAdditionCore

/-! 加法的真实零点与双向后继递推律，域和所有见证均保持对象量词。 -/
namespace PPAC.Migration.Internal.NaturalAdditionLaws
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalAdditionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem zero_value {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hz : Derives Γ (empty z)) : Derives Γ (sum w a z a) := by
  have hzW := OmegaStructureAlgebra.zero_member w z hA.base.extensionality hw hz
  have hy := NaturalAdditionCore.exists_sum hA w a z hc hw ha hzW
  obtain_object [change] Y := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc a.castSucc z.castSucc (Fin.last m))
    from hy in Ξ : Γ
  have hzY : Derives Ξ (empty z.castSucc) := by
    simpa only [Formula.raise, empty_rename] using under hz Y
  have hY : Derives Ξ Y := .hyp (Or.inl rfl)
  have heq := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w.castSucc) w.castSucc a.castSucc z.castSucc (Fin.last m) hzY (.conjR hY)
  simpa only [Formula.raise, sum_rename] using output_subst w.castSucc a.castSucc z.castSucc (Fin.last m) a.castSucc heq (.conjR hY)

theorem successor_forward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hs : Derives Γ (successor s n)) (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (sum w a s z)) :
    Derives Γ (successor z y) := by
  have hyW := NaturalAdditionCore.closure w a n y hA.base.extensionality hw ha hy
  have hrel := NaturalEvaluationStep.evaluation_step hA NaturalSuccessorStep.matrix (params w) w a n s y z hw hn hs
    (OmegaOrdinals.elements w hA.base.foundation hA.ordinalSeparation hw) (NaturalAdditionCore.recursors hA w a hc hw) hy hz
  have hstep : Derives Γ (NaturalSuccessorStep.step w y z) := by
    simpa only [NaturalSuccessorStep.matrix_rel, params] using hrel
  exact NaturalSuccessorStep.on_natural w y z hyW hstep

theorem successor_backward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y z : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hs : Derives Γ (successor s n)) (hy : Derives Γ (sum w a n y)) (hz : Derives Γ (successor z y)) :
    Derives Γ (sum w a s z) := by
  have hsW := OmegaStructureAlgebra.successor_member w s n hA.base.extensionality hw hn hs
  have ht := NaturalAdditionCore.exists_sum hA w a s hc hw ha hsW
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc a.castSucc s.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT := ArithmeticContext.under hA T
  move_facts (under · T) with [hc => hcT : closed_rename, hw => hwT]
  have haT : Derives Ξ (.mem a.castSucc w.castSucc) := under ha T
  have hnT : Derives Ξ (.mem n.castSucc w.castSucc) := under hn T
  move_facts (under · T) with [hs => hsT : successor_rename, hy => hyT : sum_rename, hz => hzT : successor_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hty := successor_forward hAT w.castSucc a.castSucc n.castSucc s.castSucc y.castSucc (Fin.last m) hcT hwT haT hnT hsT hyT (.conjR hT)
  have heq := OmegaUniversal.successor_unique (Fin.last m) z.castSucc y.castSucc hAT.base.extensionality hty hzT
  simpa only [Formula.raise, sum_rename] using output_subst w.castSucc a.castSucc s.castSucc (Fin.last m) z.castSucc heq (.conjR hT)
end PPAC.Migration.Internal.NaturalAdditionLaws
