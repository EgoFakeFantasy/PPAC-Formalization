import PPAC.Migration.CheckerTreeGeneralization
import PPAC.Migration.CheckerTreeMP
import PPAC.Migration.CheckerTreeTransforms
import PPAC.Migration.CheckerQuantifiedDistribution

namespace PPAC.Migration.CheckerModelSoundness
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeBranches
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-- Read the same model constructed from the consistency assumption all the
way to the original proof root. The term-instantiation and equality laws use
the same substituted matrix and are the only local input. -/
theorem from_con {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 2 → (Project.FirstOrderSemantics.reduct M).Domain)
    (input : Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (Project.FirstOrderSemantics.reduct M).mem (v 0))
    (ez : ∀ j, ¬ (Project.FirstOrderSemantics.reduct M).mem j (v 1))
    (laws : ∀ c Q B A, SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hM) c Q B →
      (Project.FirstOrderSemantics.reduct M).IsFunctionSpace (KuratowskiZF.interpretation hM) A (v 0) Q →
      Row (M := M) (v 0) (v 1) c A 20 ∧ Row (M := M) (v 0) (v 1) c A 23 ∧ Row (M := M) (v 0) (v 1) c A 25) :
    ¬ Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (InternalConsistency.inconsistentAt true 0) := by
  rintro ⟨p,pw,proof⟩
  let V := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  obtain ⟨Q,B,c,t,mdl,fn,accepted⟩ := CheckerTheoryModel.from_con hM v input ow ez
  obtain ⟨A,space,_⟩ := SetTheory.Internal.senv_space_l I (ModelTransfer.project_models_iff.mp hM) (v 0) mdl.2.1
  have theoryRows cert n (h : CheckerTheoryModel.Accepts (M := M) (v 0) cert n) (u) (hu : V.mem u A) :=
    accepted cert n h u ((space u).mp hu)
  obtain ⟨law20,law23,law25⟩ := laws c Q B A mdl space
  have binders (k : Fin 27) (lo : 20 ≤ k.val) (hi : k.val < 26) : Row (M := M) (v 0) (v 1) c A k := by
    have cases : k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> intro scope
    · exact law20
    · exact CheckerLogicalBinding.rule21 hM ow ez mdl space
    · exact CheckerLogicalBinding.rule22 hM ow ez mdl space
    · exact law23
    · exact CheckerLogicalBinding.rule24 hM ow ez mdl space
    · exact law25
  have cases (k : Fin 6) : Case (M := M) (v 0) (v 1) c A k := by
    have alt : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases alt with rfl | rfl | rfl | rfl | rfl | rfl <;> intro scope
    · exact logical hM ow ez (rows hM ow ez mdl space binders)
    · exact theory hM ow ez mdl space theoryRows
    · exact mp hM ow ez mdl space
    · exact generalization hM ow ez mdl space
    · exact strengthening hM ow ez mdl space
    · exact substitution hM ow ez mdl space
  let d := Fin.lastCases (motive := fun _ => V.Domain) p v
  have got := CheckerTreeBranches.all hM ow ez cases p (show V.mem p (v 0) from pw)
  exact CheckerClosedRoot.reject hM d 0 2 ow ez mdl space ((space t).mpr fn) got proof

end PPAC.Migration.CheckerModelSoundness
