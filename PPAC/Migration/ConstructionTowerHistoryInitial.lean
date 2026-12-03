/- Pinned Under.mk(identity) initial stage: build the ACTUAL first
record history and prove full validity, including all Hom/profile/identity/
composition/base-naturality clauses. Use the accepted initial value and
unchanged native constant-function producer; no supplied valid history. -/
import PPAC.Migration.ConstructionTowerHistoryLimit

namespace PPAC.Migration.ConstructionTowerHistoryInitial
ppac_model M in_universe u
open ConstructionTowerHistory (Row Records Field)
open ConstructionTowerValidity (Valid row_field)
open ForcingConditionGraphs (FunctionOn function_unique)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one output : M.Carrier .set}

theorem history_of_value (hM : FirstOrder.Theory.Models M nativeZF)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hOne : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hValue : ConstructionTowerInitial.Value hM w Q R top D mul e mark H C zero one output) :
    ∃ S, ConstructionRequestCarrier.ConstantNode one output S ∧
      Valid hM w Q R top D mul e mark H C one S := by
  obtain ⟨hObj,identity,K,hMaps,hId,hFields,hProfiles,hKF,hKG,hKZero,hNatural,hPack⟩ := hValue
  obtain ⟨z,hz0,hSucc⟩ := hOne
  have eqz := (ModelTransfer.extensionality hM).eq_of_same_members z zero
    (fun x => ⟨fun h => False.elim (hz0 x h),fun h => False.elim (hz x h)⟩)
  subst z
  have mem_one (i) : (Project.FirstOrderSemantics.reduct M).mem i one ↔ i = zero := by
    constructor
    · intro hi
      rcases (hSucc i).mp hi with hi | he
      · exact False.elim (hz i hi)
      · exact (ModelTransfer.extensionality hM).eq_of_same_members i zero he
    · intro he
      subst i
      exact hSucc.predecessor_mem
  have hzOne := (mem_one zero).mpr rfl
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨singleton,hSingleton⟩ := KP.exists_singleton (ZF.modelsKP hZF) output
  obtain ⟨S,hS,hSG⟩ := ZF.exists_constantFunction hZF (KuratowskiZF.interpretation hM)
    (source := one) ((hSingleton output).mpr rfl)
  have hFn := ((ForcingSupportSize.native_mapsTo hM one singleton S).mpr hS).1
  have hRecords : Records one S := by
    refine ⟨hFn,fun i hi => ?_⟩
    have he := (mem_one i).mp hi
    subst i
    exact ⟨D,mul,e,mark,H,C,K,identity,output,(hSG zero output).mpr ⟨hzOne,rfl⟩,hPack⟩
  have row0 : Row S zero D mul e mark H C K identity zero :=
    ⟨output,(hSG zero output).mpr ⟨hzOne,rfl⟩,hPack⟩
  have decode {i N m u a W V L f : M.Carrier .set}
      (hi : (Project.FirstOrderSemantics.reduct M).mem i one)
      (hRow : Row S i N m u a W V L f i) :
      i = zero ∧ N = D ∧ m = mul ∧ u = e ∧ a = mark ∧ W = H ∧ V = C ∧ L = K ∧ f = identity := by
    have he := (mem_one i).mp hi
    subst i
    obtain ⟨code,hc,hp⟩ := hRow
    have hec := ((hSG zero code).mp hc).2
    subst code
    obtain ⟨hN,hm,hu,ha,hW,hV,hL,hf,_⟩ := ConstructionRoundSelection.pack_injective hp hPack
    exact ⟨rfl,hN,hm,hu,ha,hW,hV,hL,hf⟩
  have comp : ConstructionProbeMappedPath.NodeMap identity identity identity :=
    hNatural zero identity identity hzOne hKZero hKZero
  refine ⟨S,hSG,hRecords,?_,?_,?_,?_⟩
  · intro i hi N m u a W V L f hRow
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := decode hi hRow
    exact ⟨hObj,hFields,hProfiles,one,_,hSucc,hKF,hKZero,hId⟩
  · intro i j N m u a W V L f N' m' u' a' W' V' L' f' t hi hj _ ri rj ht
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := decode hi ri
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := decode hj rj
    have he := function_unique hKF ht hKZero
    subst t
    exact ⟨hFields,hProfiles⟩
  · intro i j k L K' f g h hi hj hk _ _ hL hK' hf hg hh
    have ei := (mem_one i).mp hi
    have ej := (mem_one j).mp hj
    have ek := (mem_one k).mp hk
    subst i; subst j; subst k
    have eL := ConstructionTowerHistory.field_unique 6 hFn hL (row_field 6 row0)
    have eK := ConstructionTowerHistory.field_unique 6 hFn hK' (row_field 6 row0)
    subst L; subst K'
    have ef := function_unique hKF hf hKZero
    have eg := function_unique hKF hg hKZero
    have eh := function_unique hKF hh hKZero
    subst f; subst g; subst h
    exact comp
  · intro i j f g K' t hi hj _ hf hg hK' ht
    have ei := (mem_one i).mp hi
    have ej := (mem_one j).mp hj
    subst i; subst j
    have ef := ConstructionTowerHistory.field_unique 7 hFn hf (row_field 7 row0)
    have eg := ConstructionTowerHistory.field_unique 7 hFn hg (row_field 7 row0)
    have eK := ConstructionTowerHistory.field_unique 6 hFn hK' (row_field 6 row0)
    subst f; subst g; subst K'
    have et := function_unique hKF ht hKZero
    subst t
    exact comp

end PPAC.Migration.ConstructionTowerHistoryInitial
