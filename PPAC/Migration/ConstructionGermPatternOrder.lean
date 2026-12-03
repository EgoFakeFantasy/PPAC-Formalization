/- Fixed source WellOrderingRel on pattern objects. The full pattern space
at each internal alpha is unique. Collection and Union produce ONE bounding
set for every alpha in K, independent of row data and Cohen conditions.
Reuse the accepted ordinal-enumeration/order proof; object Choice is
supplied only inside the existing L interpretation. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionGermBestCoset
import PPAC.Migration.ConstructionScheduleOrder

namespace PPAC.Migration.ConstructionGermPatternOrder
ppac_model M in_universe u
open ConstructionGermEventual (Space Classes)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def PatternSpace (w N B alpha T : M.Carrier .set) : Prop := ∃ A S E,
  Space alpha B A ∧ Space w A S ∧ Classes w S E ∧ Space N E T

def patternSpace {m : Nat} (w N B alpha T : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE (.conj (ConstructionGermEventual.space alpha.succ.succ.succ B.succ.succ.succ 2)
    (.conj (ConstructionGermEventual.space w.succ.succ.succ 2 1)
      (.conj (ConstructionGermEventual.classes w.succ.succ.succ 1 0)
        (ConstructionGermEventual.space N.succ.succ.succ 0 T.succ.succ.succ))))))

interpret_project_formula patternSpace {m} (w N B alpha T) ↔ PatternSpace
  closed_with [ConstructionGermEventual.space_freeClosed, ConstructionGermEventual.classes_freeClosed]
  interpreted_with [ConstructionGermEventual.space_semantics hM, ConstructionGermEventual.classes_semantics hM]

theorem function_space_unique (hM : FirstOrder.Theory.Models M nativeZF) {A B S T : M.Carrier .set}
    (hS : Space A B S) (hT : Space A B T) : S = T :=
  (ModelTransfer.extensionality hM).eq_of_same_members S T (fun f => (hS f).trans (hT f).symm)

theorem pattern_space_unique (hM : FirstOrder.Theory.Models M nativeZF) {w N B alpha T U : M.Carrier .set}
    (hT : PatternSpace w N B alpha T) (hU : PatternSpace w N B alpha U) : T = U := by
  obtain ⟨A,S,E,hA,hS,hE,hT⟩ := hT
  obtain ⟨A',S',E',hA',hS',hE',hU⟩ := hU
  have ea := function_space_unique hM hA' hA
  subst A'
  have es := function_space_unique hM hS' hS
  subst S'
  have ee := (ModelTransfer.extensionality hM).eq_of_same_members E' E (fun C => (hE' C).trans (hE C).symm)
  subst E'
  exact function_space_unique hM hT hU

theorem exists_pattern_space (hM : FirstOrder.Theory.Models M nativeZF)
    {w : M.Carrier .set} (N B alpha : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) : ∃ T, PatternSpace w N B alpha T := by
  obtain ⟨A,hA⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) alpha B
  obtain ⟨S,E,_,hS,_,hE,_,_⟩ := ConstructionGermEventual.construction hM A hw
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) N E
  exact ⟨T,A,S,E,(fun f => (hA f).trans (ForcingSupportSize.native_mapsTo hM alpha B f).symm),hS,hE,
    (fun f => (hT f).trans (ForcingSupportSize.native_mapsTo hM N E f).symm)⟩

def Covers (w N B K O : M.Carrier .set) : Prop := ∀ alpha T,
  (Project.FirstOrderSemantics.reduct M).mem alpha K → PatternSpace w N B alpha T →
    (Project.FirstOrderSemantics.reduct M).MemberSubset T O

def covers {m : Nat} (w N B K O : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.imp (.mem (.bound 1) (.bound K.succ.succ))
    (.imp (patternSpace w.succ.succ N.succ.succ B.succ.succ 1 0)
      (Project.Formula.subset (.bound 0) (.bound O.succ.succ)))))

interpret_project_formula covers {m} (w N B K O) ↔ Covers
  closed_with [patternSpace_freeClosed, Project.Formula.subset]
  interpreted_with [Project.Formula.satisfies_subset_iff, patternSpace_semantics hM]

theorem exists_cover (hM : FirstOrder.Theory.Models M nativeZF)
    {w : M.Carrier .set} (N B K : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) : ∃ O, Covers w N B K O := by
  let schema : Project.BinarySchema 3 := { body := patternSpace 2 3 4 1 0, freeClosed := patternSpace_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases w (Fin.cases N (fun _ => B)), free := fun _ => K }
  have he alpha T : schema.denote env alpha T ↔ PatternSpace w N B alpha T :=
    patternSpace_semantics hM ((env.push alpha).push T) 2 3 4 1 0
  obtain ⟨family,hFamily⟩ := ZF.collection_exists_d (ModelTransfer.project_models_iff.mp hM) schema env K (by
    intro alpha _
    obtain ⟨T,hT⟩ := exists_pattern_space hM N B alpha hw
    exact ⟨T,(he alpha T).mpr hT⟩)
  obtain ⟨O,hO⟩ := KP.exists_union (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) family
  refine ⟨O,?_⟩
  intro alpha T ha hT P hP
  obtain ⟨U,hU,hSpaceU⟩ := hFamily alpha ha
  have eq := pattern_space_unique hM ((he alpha U).mp hSpaceU) hT
  subst U
  exact (hO P).mpr ⟨T,hU,hP⟩

theorem exists_order (hM : FirstOrder.Theory.Models M nativeZF)
    (hc : ConstructionDirectedCardinality.Choice (M := M)) (A : M.Carrier .set) :
    ∃ r, (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) r A :=
  ConstructionScheduleOrder.exists_well_order hM hc A

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hc : ConstructionDirectedCardinality.Choice (M := M)) {w : M.Carrier .set} (N B K : M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) : ∃ O order,
      Covers w N B K O ∧ (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) order O := by
  obtain ⟨O,hO⟩ := exists_cover hM N B K hw
  obtain ⟨order,hOrder⟩ := exists_order hM hc O
  exact ⟨O,order,hO,hOrder⟩


end PPAC.Migration.ConstructionGermPatternOrder
