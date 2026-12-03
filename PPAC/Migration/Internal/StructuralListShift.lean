import PPAC.Migration.Internal.StructuralListShiftInduction

/-! 原投影一步种子后的真实迭代移位等值和双条件，索引为全部内部自然数。 -/
namespace PPAC.Migration.Internal.StructuralListShift
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListProjectionSyntax StructuralListIterationTransport StructuralListShiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem shift_equal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a b r s y z : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) (hs : Derives Γ (successor s r))
    (hab : Derives Γ (step head w a b)) (hy : Derives Γ (iteration head w a s y))
    (hz : Derives Γ (iteration head w b r z)) : Derives Γ (.equal y z) := by
  have hu := exists_value hZ head w a r hw hr
  obtain_object [change] U := iteration head w.castSucc a.castSucc r.castSucc (Fin.last m) from hu in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ U
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw U
  have hr1 : Derives Δ (.mem r.castSucc w.castSucc) := under hr U
  move_facts (under · U) with [hs => hs1 : successor_rename, hab => hab1 : step_rename, hy => hy1 : iteration_rename,
    hz => hz1 : iteration_rename]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have hc := StructuralListShiftInduction.at_index hZ1 head _ _ _ _ hw1 hr1 hab1
  have hother := at_values head _ _ _ _ _ _ hc hU hz1
  have hnext := StructuralListProjectionRecursion.iteration_step hZ1 head _ _ _ _ _ _ hw1 hr1 hs1 hU hy1
  exact StructuralListProjection.functional_point hZ1 head _ _ _ _ hw1 hnext hother

theorem shift_forward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a b r s y : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) (hs : Derives Γ (successor s r))
    (hab : Derives Γ (step head w a b)) (hy : Derives Γ (iteration head w a s y)) : Derives Γ (iteration head w b r y) := by
  have hz := exists_value hZ head w b r hw hr
  obtain_object [change] Z := iteration head w.castSucc b.castSucc r.castSucc (Fin.last m) from hz in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ Z
  move_facts (under · Z) with [hw => hw1, hs => hs1 : successor_rename, hab => hab1 : step_rename,
    hy => hy1 : iteration_rename]
  have hZval : Derives Δ Z := .hyp (Or.inl rfl)
  have heq := shift_equal hZ1 head _ _ _ _ _ _ _ hw1 (under hr Z) hs1 hab1 hy1 hZval
  have hout := value_subst head _ _ _ _ _ (eq_symm heq) hZval
  simpa only [Formula.raise, iteration_rename] using hout

theorem shift_backward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w a b r s y : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) (hs : Derives Γ (successor s r))
    (hab : Derives Γ (step head w a b)) (hy : Derives Γ (iteration head w b r y)) : Derives Γ (iteration head w a s y) := by
  have hsW := OmegaStructureAlgebra.successor_member w s r (ZFContext.arithmetic hZ).base.extensionality hw hr hs
  have hz := exists_value hZ head w a s hw hsW
  obtain_object [change] Z := iteration head w.castSucc a.castSucc s.castSucc (Fin.last m) from hz in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ Z
  move_facts (under · Z) with [hw => hw1, hs => hs1 : successor_rename, hab => hab1 : step_rename,
    hy => hy1 : iteration_rename]
  have hZval : Derives Δ Z := .hyp (Or.inl rfl)
  have heq := shift_equal hZ1 head _ _ _ _ _ _ _ hw1 (under hr Z) hs1 hab1 hZval hy1
  have hout := value_subst head _ _ _ _ _ heq hZval
  simpa only [Formula.raise, iteration_rename] using hout
end PPAC.Migration.Internal.StructuralListShift
