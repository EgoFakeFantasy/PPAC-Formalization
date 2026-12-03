/- Pinned Algebra/PlacementExtensions.countable_obstructions/exists_fresh_member,
consumed by Construction/DiagramPlacements.witness_placement:129.
Rows are INTERNAL set relations; disjointness is between distinct internal
indices. Reuse Separation and the existing ground-choice uniformization.
The budget is arbitrary; internal omega gives the source countable case. -/
import PPAC.Migration.ConstructionConcreteBase

namespace PPAC.Migration.ConstructionPlacementFreshness
ppac_model M in_universe u
open ForcingSupportSize (Small)
set_option maxRecDepth 8192

def DisjointRows (K R : M.Carrier .set) : Prop :=
  ∀ i j x, (Project.FirstOrderSemantics.reduct M).mem i K →
    (Project.FirstOrderSemantics.reduct M).mem j K →
    PureKuratowski.PairMember M i x R → PureKuratowski.PairMember M j x R → i = j

def Obstructions (K R C A : M.Carrier .set) : Prop :=
  ∀ i, (Project.FirstOrderSemantics.reduct M).mem i A ↔
    (Project.FirstOrderSemantics.reduct M).mem i K ∧
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x C ∧ PureKuratowski.PairMember M i x R

def Fresh (K R C i : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem i K ∧
    ∀ x, (Project.FirstOrderSemantics.reduct M).mem x C → ¬ PureKuratowski.PairMember M i x R

theorem exists_obstructions (hM : FirstOrder.Theory.Models M nativeZF)
    (K R C : M.Carrier .set) : ∃ A, Obstructions K R C A := by
  let schema : Project.UnarySchema 2 := {
    body := .existsE (.conj (.mem (.bound 0) (.bound 2))
      (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) (.bound 0) (.bound 3))) }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := Fin.cases C (fun _ => R), free := fun _ => K }
  obtain ⟨A,hA⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env K
  refine ⟨A,fun i => ?_⟩
  simpa only [schema,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_orderedPairMem_iff
      (KuratowskiZF.interpretation hM)] using! hA i

/-- A disjoint row family has at most as many obstructed rows as coordinates
in C. The chosen witnesses form an actual internal injection into C. -/
theorem obstructions_small (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {K R C A bound : M.Carrier .set} (hRows : DisjointRows K R)
    (hA : Obstructions K R C A) (hC : Small C bound) : Small A bound := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨F,hF,hSelect⟩ := ExistingSmallUnion.uniformize_l I
    (ConstructionDirectedCardinality.models_zfc hM hChoice)
    (X := A) (Y := C) (R := R) (fun i hi => ((hA i).mp hi).2)
  have hInjective : (Project.FirstOrderSemantics.reduct M).IsSetInjectionFromTo I F A C := by
    refine ⟨hF,fun i j x hix hjx => ?_⟩
    exact hRows i j x ((hA i).mp (hF.input_mem_of_pairMember hix)).1
      ((hA j).mp (hF.input_mem_of_pairMember hjx)).1 (hSelect i x hix) (hSelect j x hjx)
  obtain ⟨G,hG⟩ := (ForcingSupportSize.native_small hM C bound).mp hC
  exact (ForcingSupportSize.native_small hM A bound).mpr
    (ZF.exists_compositionInjection hZF I hInjective hG)

theorem exists_fresh (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {K R C bound : M.Carrier .set} (hRows : DisjointRows K R)
    (hC : Small C bound) (hK : ¬ Small K bound) : ∃ i, Fresh K R C i := by
  obtain ⟨A,hA⟩ := exists_obstructions hM K R C
  have hSmall := obstructions_small hM hChoice hRows hA hC
  apply Classical.byContradiction
  intro hn
  have hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset K A := by
    intro i hi
    apply (hA i).mpr
    refine ⟨hi,?_⟩
    apply Classical.byContradiction
    intro hNo
    exact hn ⟨i,hi,fun x hx hix => hNo ⟨x,hx,hix⟩⟩
  exact hK (ForcingSupportSize.small_subset hM hSub hSmall)

end PPAC.Migration.ConstructionPlacementFreshness
