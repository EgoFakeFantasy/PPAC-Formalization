import PPAC.Migration.Internal.StructuralListUnits

/-! 原Nil实际值恰为内部一；完整唯一纤维和叶0的内部二值封装。 -/
namespace PPAC.Migration.Internal.StructuralNil
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic StructuralListSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem raw_unit {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (he : Derives Γ (successor e z)) : Derives Γ (StructuralNodeSyntax.raw w z z e) :=
  StructuralNodeSyntax.intro_raw w z z e z (GodelUnpairTransitions.zero_code hZ w z hw hz) he

theorem at_unit {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (he : Derives Γ (successor e z)) : Derives Γ (nilCode w e) :=
  intro_nil w e z hz (raw_unit hZ w z e hw hz he)

theorem value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (he : Derives Γ (successor e z))
    (hn : Derives Γ (nilCode w n)) : Derives Γ (.equal n e) := by
  let N := nilWitness w n
  let Δ := Context.add N (Context.image Formula.raise Γ)
  apply eliminate_nil w n _ hn
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ N
  move_facts (under · N) with [hw => hw1, hz => hz1 : empty_rename, he => he1 : successor_rename]
  have hN : Derives Δ N := .hyp (Or.inl rfl)
  have hzs := OmegaUniversal.empty_unique z.castSucc (Fin.last m) (ZFContext.arithmetic hZ1).base.extensionality hz1 (.conjL hN)
  have hes := GodelUnpairArithmetic.successor_base_subst _ _ _ hzs he1
  have hsW := OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic hZ1).base.extensionality hw1 (.conjL hN)
  exact StructuralNodeCore.unique hZ1 _ _ _ _ _ hw1 hsW hsW (.conjR hN) (raw_unit hZ1 _ _ _ hw1 (.conjL hN) hes)

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (nilCode w n)) : Derives Γ (.mem n w) := by
  let N := nilWitness w n
  let Δ := Context.add N (Context.image Formula.raise Γ)
  apply eliminate_nil w n _ hn
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ N
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw N
  have hN : Derives Δ N := .hyp (Or.inl rfl)
  exact StructuralNodeProperties.range hZ1 _ _ _ _ hw1 (.conjR hN)

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n r : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (nilCode w n)) (hr : Derives Γ (nilCode w r)) : Derives Γ (.equal n r) := by
  let U := unitWitness m
  let Δ := Context.add U (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply StructuralListUnits.with_units w _ hw
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under_two hZ U
  move_facts (OrderedPairElimination.under_two · U) with [hw => hw2, hn => hn2, hr => hr2]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  exact eq_trans (value hZ2 _ _ _ _ hw2 (.conjL hU) (.conjR hU) hn2) (eq_symm (value hZ2 _ _ _ _ hw2 (.conjL hU) (.conjR hU) hr2))

theorem unique_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) : Derives Γ (fiberNil w) := by
  let U := unitWitness m
  let Δ := Context.add U (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply StructuralListUnits.with_units w _ hw
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under_two hZ U
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using OrderedPairElimination.under_two hw U
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heW := StructuralListUnits.member hZ2 _ _ _ hw2 (.conjL hU) (.conjR hU)
  have hn := at_unit hZ2 _ _ _ hw2 (.conjL hU) (.conjR hU)
  have hu : Derives Δ (.all ((nilCode w.castSucc.castSucc.castSucc (Fin.last (m+2))).imp (.equal (Fin.last (m+2)) (Fin.last (m+1)).castSucc))) := by
    assume_object [1] N : nilCode w.castSucc.castSucc.castSucc (Fin.last (m+2)) in_context Ξ := (Context.image Formula.raise Δ)
    have hZ3 : ZFContext.Evidence Ξ := ZFContext.under hZ2 N
    have hw3 : Derives Ξ (omega w.castSucc.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw2 N
    have hz3 : Derives Ξ (empty (Fin.last m).castSucc.castSucc) := by simpa only [Formula.raise, empty_rename] using under (Derives.conjL hU) N
    have he3 : Derives Ξ (successor (Fin.last (m+1)).castSucc (Fin.last m).castSucc.castSucc) := by simpa only [Formula.raise, successor_rename] using under (Derives.conjR hU) N
    exact value hZ3 _ _ _ _ hw3 hz3 he3 (.hyp (Or.inl rfl))
  have hout : Derives Δ (fiberNil w.castSucc.castSucc) := by
    apply Derives.exI (Fin.last (m+1))
    simp only [Formula.instantiate, Formula.rename, nilCode_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI (.conjI heW hn) hu
  simpa only [Formula.raise, fiberNil_rename] using hout
end PPAC.Migration.Internal.StructuralNil
