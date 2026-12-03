import PPAC.Migration.Internal.StructuralListEndSyntax

/-! 实际长度下的Nil终端：Nil零点，Cons通过精确前驱长度和真实tail移位对齐。 -/
namespace PPAC.Migration.Internal.StructuralListEndRules
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax StructuralListProjectionSyntax StructuralListLengthSyntax StructuralListEndSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem from_nil {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n l y : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (nilCode w n)) (hl : Derives Γ (hasLength w n l))
    (hy : Derives Γ (iteration false w n l y)) : Derives Γ (nilCode w y) := by
  have hz := StructuralListLengthRules.nil_empty hZ w n l hw hn hl
  have heq := StructuralListProjectionRecursion.iteration_zero false w n l y hz hy
  exact StructuralListTraceOrder.nil_output_subst w n y (eq_symm heq) hn

theorem from_cons {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t n l y : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (consCode w h t n)) (hl : Derives Γ (hasLength w n l))
    (hy : Derives Γ (iteration false w n l y)) (he : Derives Γ (ends w t)) : Derives Γ (nilCode w y) := by
  have hp := StructuralListLengthRules.cons_predecessor hZ w h t n l hw hh ht hc hl
  let P := ((Formula.mem (Fin.last m) w.castSucc).conj (successor l.castSucc (Fin.last m))).conj
    (hasLength w.castSucc t.castSucc (Fin.last m))
  let Δ := Context.add P (Context.image Formula.raise Γ)
  change Derives Γ (.ex P) at hp
  apply Derives.exE (p := P) hp
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ P
  move_facts (under · P) with [hw => hw1, hc => hc1, hy => hy1 : iteration_rename, he => he1]
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have hst : Derives Δ (StructuralListProjectionSyntax.step false w.castSucc n.castSucc t.castSucc) :=
    .disjL (StructuralListProjection.selected_cons false _ _ _ _ (under hh P) (under ht P) hc1)
  have htail := StructuralListShift.shift_forward hZ1 false w.castSucc n.castSucc t.castSucc (Fin.last m) l.castSucc y.castSucc
    hw1 (.conjL (.conjL hP)) (.conjR (.conjL hP)) hst hy1
  have hout := StructuralListEndSyntax.at_values _ _ _ _ he1 (.conjR hP) htail
  simpa only [Formula.raise, nilCode_rename] using hout
end PPAC.Migration.Internal.StructuralListEndRules
