import PPAC.Migration.CheckerModelSoundness
import PPAC.Migration.CheckerInstanceEquality

namespace PPAC.Migration.InternalConsistency
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384

/-- Relative consistency for the original six-rule checker, using the
symmetric structure constructed from the internal consistency of ZF. -/
theorem ppac_consistency : FirstOrder.Derives nativeZF [] goal := by
  apply ModelTransfer.derives
  intro M hM consistent
  let V := Project.FirstOrderSemantics.reduct M
  apply (Translation.realizes_sentence M _).mpr
  rintro ⟨w,omega,bad⟩
  let e : Fin 1 → V.Domain := Fin.lastCases w Fin.elim0
  have ow : ConstructibleParameters.omegaValue V.mem w :=
    (ConstructibleParameters.omega_at V.mem e 0).mp omega
  obtain ⟨z,_,ez⟩ := ConstructibleParameters.numeral_exists hM 0 ow
  let v : Fin 2 → V.Domain := Fin.cases w (fun _ => z)
  have input : Source.Formula.Realize V.mem v (con false) := by
    rw [← con_rename (m := 0) false (Fin.elim0 : Fin 0 → Fin 2), DefinableMinimaChoice.realize_rename]
    have hs := (Translation.realizes_sentence M _).mp consistent
    change Source.Formula.Realize V.mem (fun i : Fin 0 => v i.elim0) _
    rw [show (fun i : Fin 0 => v i.elim0) = Fin.elim0 from funext (fun i => i.elim0)]
    exact hs
  apply CheckerModelSoundness.from_con hM v input ow ez (fun c Q B A mdl space =>
    ⟨CheckerLogicalBinding.rule20 hM ow ez mdl space, CheckerLogicalBinding.rule23 hM ow ez mdl space,
      CheckerLogicalBinding.rule25 hM ow ez mdl space⟩)
  let r : Fin 1 → Fin 2 := fun _ => 0
  have keep (i : Fin 1) : v (r i) = e i := by
    have hi : i = 0 := by omega
    subst i
    rfl
  have moved := CheckerAtomReading.move (E := V.mem) r keep (show Source.Formula.Realize V.mem e (inconsistentAt true 0) from bad)
  rwa [inconsistentAt_rename] at moved

end PPAC.Migration.InternalConsistency
