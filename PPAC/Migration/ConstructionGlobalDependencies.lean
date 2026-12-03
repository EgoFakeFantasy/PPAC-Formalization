/- Pinned CellTowers.dependencies/dependencies_countable/dependencies_at.
Use the SAME first-appearance index, selected cell family and local coefficient
rows. This is a global internal set function on the original terminal monoid. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionStepCellSelection

namespace PPAC.Migration.ConstructionGlobalDependencies
ppac_model M in_universe u
open ConstructionFirstAppearance (At NewAt Timeline Index)
open ForcingConditionGraphs (FunctionOn function_unique)
open ForcingWithTopCarrier (Empty)
open ConstructionCountableConservativeHull (Dependencies)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Value (zero I R bottom S index cells x Y : M.Carrier .set) : Prop :=
  (At S bottom x ∧ Empty (M := M) Y) ∨
    ∃ i cell deps, PureKuratowski.PairMember M x i index ∧ NewAt I R S i x ∧
      PureKuratowski.PairMember M i cell cells ∧ ConstructionStepCell.DependencyField zero cell deps ∧
      PureKuratowski.PairMember M x Y deps

def Graph (zero V I R bottom S index cells deps : M.Carrier .set) : Prop :=
  FunctionOn V deps ∧ ∀ x Y, PureKuratowski.PairMember M x Y deps ↔
    (Project.FirstOrderSemantics.reduct M).mem x V ∧ Value zero I R bottom S index cells x Y

def value {m : Nat} (zero I R bottom S index cells x Y : Fin m) : Project.Formula 1 m :=
  (.disj (.conj (ConstructionFirstAppearance.atStage S bottom x) (Project.Formula.isEmpty (.bound Y))) (.existsE (.existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge index.succ.succ.succ x.succ.succ.succ 2)) (.conj (ConstructionFirstAppearance.newAt I.succ.succ.succ R.succ.succ.succ S.succ.succ.succ 2 x.succ.succ.succ) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge cells.succ.succ.succ 2 1)) (.conj (ConstructionStepCell.dependencyField zero.succ.succ.succ 1 0) (ProjectSyntax.encode id (Source.SetLanguage.edge 0 x.succ.succ.succ Y.succ.succ.succ))))))))))

interpret_project_formula value {m} (zero I R bottom S index cells x Y) ↔ Value
  closed_with [ConstructionFirstAppearance.atStage_freeClosed, ConstructionFirstAppearance.newAt_freeClosed,
    ConstructionStepCell.dependencyField_freeClosed, ProjectSyntax.freeClosed, Project.Formula.isEmpty]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    Project.Formula.satisfies_isEmpty_iff, ConstructionFirstAppearance.atStage_semantics hM,
    ConstructionFirstAppearance.newAt_semantics hM, ConstructionStepCell.dependencyField_semantics hM]

/-- The exact local row at any first-appearance stage; no new coefficient choice. -/
theorem value_at (hM : FirstOrder.Theory.Models M nativeZF)
    {zero V I R bottom S index cells i cell deps x Y : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hCells : FunctionOn I cells) (hi : NewAt I R S i x)
    (hCell : PureKuratowski.PairMember M i cell cells)
    (hField : ConstructionStepCell.DependencyField zero cell deps) :
    Value zero I R bottom S index cells x Y ↔ PureKuratowski.PairMember M x Y deps := by
  constructor
  · rintro (⟨hb,_⟩ | ⟨j,c,d,_,hj,hc,hf,hY⟩)
    · exact (ConstructionFirstAppearance.newAt_not_bottom hM hT hi hb).elim
    · have he := ConstructionFirstAppearance.newAt_unique hM hT hj hi
      subst j
      have hec := function_unique hCells hc hCell
      subst c
      have hed := ConstructionStepCell.dependencyField_unique hf hField
      subst d
      exact hY
  · exact fun hY => Or.inr ⟨i,cell,deps,ConstructionFirstAppearance.index_at hM hT hIndex hi,hi,hCell,hField,hY⟩

theorem value_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV I R bottom S index cells x : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV unitV I R S cells)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x V) :
    ∃ Y, Value zero I R bottom S index cells x Y := by
  classical
  by_cases hb : At S bottom x
  · obtain ⟨Y,hY⟩ := ForcingWithTopCarrier.exists_empty hM
    exact ⟨Y,Or.inl ⟨hb,hY⟩⟩
  · obtain ⟨i,hi⟩ := ConstructionFirstAppearance.exists_newAt hM hT hx hb
    obtain ⟨cell,j,D,T,deps,hCell,_,_,_,_,_,hField,hDeps,hxT,_⟩ := hNew i x hi
    obtain ⟨Y,hY,_⟩ := hDeps.1.2 x hxT
    exact ⟨Y,Or.inr ⟨i,cell,deps,ConstructionFirstAppearance.index_at hM hT hIndex hi,hi,hCell,hField,hY⟩⟩

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV I R bottom S index cells x Y Z : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hCells : FunctionOn I cells)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV unitV I R S cells)
    (hy : Value zero I R bottom S index cells x Y)
    (hz : Value zero I R bottom S index cells x Z) : Y = Z := by
  rcases hy with ⟨hb,he⟩ | ⟨i,cell,deps,hix,hi,hCell,hField,hY⟩
  · rcases hz with ⟨_,he'⟩ | ⟨i,_,_,_,hi,_⟩
    · exact (ModelTransfer.extensionality hM).eq_of_same_members Y Z
        (fun z => ⟨fun h => (he z h).elim,fun h => (he' z h).elim⟩)
    · exact (ConstructionFirstAppearance.newAt_not_bottom hM hT hi hb).elim
  · obtain ⟨c,j,D,T,d,hc,_,_,_,_,_,hf,hd,_,_⟩ := hNew i x hi
    have hy' := (value_at hM hT hIndex hCells hi hc hf).mp
      (Or.inr ⟨i,cell,deps,hix,hi,hCell,hField,hY⟩)
    have hz' := (value_at hM hT hIndex hCells hi hc hf).mp hz
    exact function_unique hd.1 hy' hz'

theorem value_small (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV I R bottom S index cells x Y : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hCells : FunctionOn I cells)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV unitV I R S cells)
    (hy : Value zero I R bottom S index cells x Y) :
    (Project.FirstOrderSemantics.reduct M).MemberSubset Y V ∧ ForcingSupportSize.Small Y w := by
  rcases hy with ⟨_,he⟩ | ⟨i,cell,deps,hix,hi,hCell,hField,hY⟩
  · exact ⟨fun z hz => (he z hz).elim,ForcingSupportSize.small_empty hM w he⟩
  · obtain ⟨c,j,D,T,d,hc,_,_,hTj,_,_,hf,hd,_,_⟩ := hNew i x hi
    have hY' := (value_at hM hT hIndex hCells hi hc hf).mp
      (Or.inr ⟨i,cell,deps,hix,hi,hCell,hField,hY⟩)
    have hSmall := hd.2 x Y hY'
    exact ⟨fun z hz => hT.2.2.2.2.1 j z ⟨T,hTj,hSmall.1 z hz⟩,hSmall.2⟩

/-- Separation/Replacement produces the global function, including empty bottom rows. -/
theorem assembly (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV I R bottom S index cells : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hCells : ConstructionStepCellSelection.Graph hM w zero one V GV unitV I R S cells)
    (hNew : ConstructionStepCellSelection.AtNew hM w zero one V GV unitV I R S cells) :
    ∃ deps, Graph zero V I R bottom S index cells deps ∧ Dependencies w V deps := by
  let schema : Project.BinarySchema 7 := {
    body := value 2 3 4 5 6 7 8 1 0
    freeClosed := value_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases zero (Fin.cases I (Fin.cases R (Fin.cases bottom
      (Fin.cases S (Fin.cases index (fun _ => cells))))))
    free := fun _ => zero }
  have he x Y : schema.denote env x Y ↔ Value zero I R bottom S index cells x Y :=
    value_semantics hM ((env.push x).push Y) 2 3 4 5 6 7 8 1 0
  have ht : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x V → ∃ Y, schema.denote env x Y := by
    intro x hx
    obtain ⟨Y,hY⟩ := value_total hM hT hIndex hNew hx
    exact ⟨Y,(he x Y).mpr hY⟩
  have hu : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x V → ∀ Y Z,
      schema.denote env x Y → schema.denote env x Z → Y = Z :=
    fun _ _ _ _ hy hz => value_unique hM hT hIndex hCells.1 hNew ((he _ _).mp hy) ((he _ _).mp hz)
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨A,hA⟩ := ZF.exists_functionalImageOn hZF schema env V ht hu
  obtain ⟨deps,hDeps,hGraph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF
    (KuratowskiZF.interpretation hM) schema env ht hu
    (fun x Y hx hY => (hA Y).mpr ⟨x,hx,hY⟩)
  have hg : Graph zero V I R bottom S index cells deps :=
    ⟨((ForcingSupportSize.native_mapsTo hM V A deps).mpr hDeps).1,
      fun x Y => (hGraph x Y).trans (and_congr_right fun _ => he x Y)⟩
  exact ⟨deps,hg,hg.1,fun x Y hY => value_small hM hT hIndex hCells.1 hNew ((hg.2 x Y).mp hY).2⟩

/-- Source dependencies_at: equality with the row of the SAME selected local graph. -/
theorem dependencies_at (hM : FirstOrder.Theory.Models M nativeZF)
    {zero V I R bottom S index cells deps i cell localDeps x Y : M.Carrier .set}
    (hT : Timeline hM V I R bottom S) (hIndex : Index V I R bottom S index)
    (hCells : FunctionOn I cells) (hg : Graph zero V I R bottom S index cells deps)
    (hi : NewAt I R S i x) (hc : PureKuratowski.PairMember M i cell cells)
    (hf : ConstructionStepCell.DependencyField zero cell localDeps) :
    PureKuratowski.PairMember M x Y deps ↔ PureKuratowski.PairMember M x Y localDeps := by
  rw [hg.2 x Y]
  have hx : (Project.FirstOrderSemantics.reduct M).mem x V := by
    obtain ⟨_,j,_,hj,_⟩ := hi
    exact hT.2.2.2.2.1 j x hj
  exact ⟨fun h => (value_at hM hT hIndex hCells hi hc hf).mp h.2,
    fun h => ⟨hx,(value_at hM hT hIndex hCells hi hc hf).mpr h⟩⟩

end PPAC.Migration.ConstructionGlobalDependencies
