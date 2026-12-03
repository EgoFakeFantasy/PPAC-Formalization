/- Pinned ConcreteQuotients.component_selector_dense:249 and
component_selected_covariant:259. Consume the SAME actual saturated row,
countable germ quotient, detectors, regular Hartogs bound and Selected graph.
No abstract countability, separation, shared-order or nonempty-quotient oracle. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionGermConditionSelector
import PPAC.Migration.ConstructionCountableGerms

namespace PPAC.Migration.ConstructionConcreteSelector
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection Small)
open ConstructionTowerHistory (Row)
open ForcingConditionGraphs (CompositionGraph function_input)
open ForcingCohenCoordinates (Cartesian)
open ForcingCohenConditions (Condition)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The identity in the actual component stabilizer supplies a germ class. -/
theorem quotient_nonempty (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H G : M.Carrier .set}
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hq : Injection D I q) (hH : ConstructionGermCosets.Carrier D I mul q root H)
    (hG : ConstructionGermCosets.Classes w D chain H G) :
    ∃ c, (Project.FirstOrderSemantics.reduct M).mem c G := by
  obtain ⟨id,hId,hIdentity⟩ := ForcingConditionGraphs.exists_identity hM I
  have hComp (r : M.Carrier .set) (hr : MapsTo D I r) : CompositionGraph D id r r := by
    intro x y
    constructor
    · intro hxy
      exact ⟨function_input hr.1 hxy,y,hxy,(hIdentity y y).mpr ⟨hr.2 x y hxy,rfl⟩⟩
    · rintro ⟨_,z,hxz,hzy⟩
      exact ((hIdentity z y).mp hzy).2 ▸ hxz
  have hCommon := hChain.2.2.2.1 zero root hChain.2.1
  obtain ⟨r,a,U,s,b,V,hCode,_,hVertex,_,_⟩ := hCommon
  have hStab : ConstructionCountableAlignments.Stabilizes D I mul q root id :=
    ⟨hId,hComp q hq.1,root,⟨r,a,U,r,hCode,hCode,hVertex,hVertex,hComp r hVertex.1.1⟩,
      hChain.2.2.2.1 zero root hChain.2.1⟩
  obtain ⟨c,hClass⟩ := ConstructionGermCosets.exists_class hM w D chain H id
  exact ⟨c,(hG c).mpr ⟨id,(hH id).mpr hStab,hClass⟩⟩

/-- Dense domain of the actual selector, with an actual value at each extension. -/
def Dense (w S f : M.Carrier .set) : Prop := ∀ p, Condition S w p →
  ∃ r c, Condition S w r ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset p r ∧
    PureKuratowski.PairMember M r c f

def dense {m : Nat} (w S f : Fin m) : Project.Formula 1 m :=
  .forallE (.imp (ProjectSyntax.encode id (ForcingCohenConditions.condition S.succ w.succ 0))
    (.existsE (.existsE (.conj (ProjectSyntax.encode id (ForcingCohenConditions.condition S.succ.succ.succ w.succ.succ.succ 1))
      (.conj (Project.Formula.subset (.bound 2) (.bound 1))
        (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ 1 0)))))))

interpret_project_formula dense {m} (w S f) ↔ Dense
  closed_with [ProjectSyntax.freeClosed, Project.Formula.subset]
  interpreted_with [Project.Formula.satisfies_subset_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingCohenConditions.condition_semantics (M := M), KuratowskiZF.source_edge]

/-- All witnesses are internal sets and belong to this SAME concrete component. -/
def Result (hM : FirstOrder.Theory.Models M nativeZF) (w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f : M.Carrier .set) : Prop :=
  ConstructionGermCosets.Result w D I mul q root chain group quotient projection ∧
  ConstructionGermDetectors.Representatives group quotient reps ∧
  ConstructionGermDetectors.Nonidentity w D chain quotient reps N ∧
  Cartesian N w X ∧ ConstructionGermDetectors.Detectors D I chain X reps det ∧
  ConstructionGermDetectorSites.Covers w group det J ∧ Small J w ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset J I ∧
  ConstructionGermSeparation.Separation w D chain group N det ∧
  ForcingWithTopCarrier.Empty zero ∧ (Project.FirstOrderSemantics.reduct M).SuccessorOf hi zero ∧
  (Project.FirstOrderSemantics.reduct M).SuccessorOf bits hi ∧ Cartesian I kappa coords ∧ Cartesian coords bits S ∧
  ConstructionGermPatternOrder.Covers w N bits kappa O ∧
  (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) order O ∧
  ConstructionGermConditionSelector.Selector w D chain group quotient N kappa coords bits zero hi det order S Psel f ∧ Dense w S f

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q values top mul unit mark H C zero one u K mu B history P outerF kappa V GV e markV HV CV terminalLegs baseV labels q root vertices chain : M.Carrier .set}
    (hctx : ConstructionSaturationIterationCases.Context hM w Q values top w mul unit mark H C zero one u K mu B)
    (hrec : ConstructionSaturationIteration.Recursive hM w Q values top w mul unit mark H C zero one K mu B B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : ConstructionTowerTransitions.Matrix B history zero P outerF)
    (hr : Row history kappa V GV e markV HV CV terminalLegs baseV kappa)
    (hX : ConstructionComponentCarrier.Carrier V labels GV q vertices)
    (hC : ConstructionComponentCofinal.Chain w V labels GV q zero root vertices chain)
    (hq : Injection V labels q) :
    ∃ group quotient projection reps N X det J hi bits coords S O order Psel f,
      Result hM w V labels GV q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f := by
  obtain ⟨group,quotient,projection,hGerm⟩ := ConstructionCountableGerms.construction hM hOrder hChoice hctx hrec hindex hf hr hX hC hq
  have hctxCopy := hctx
  obtain ⟨hw,_,_,_,_,_,_,hz,hzw,_⟩ := hctxCopy
  have hv := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice hctx hrec (fun _ h => h)).1
  have hV := (hv.2.1 kappa hindex.2.2.2.1.predecessor_mem V GV e markV HV CV terminalLegs baseV hr).1
  obtain ⟨reps,N,X,det,J,hReps,hN,hProd,hDet,_,_,hSmall,hJI,hSites⟩ :=
    ConstructionGermDetectorSites.construction hM hChoice hw hzw hC hGerm.1 hGerm.2.2.1 hGerm.2.2.2.2.1
  have hNX : Cartesian N w X := hProd
  have hSep : ConstructionGermSeparation.Separation w V chain group N det := by
    intro g h c d
    exact ConstructionGermSeparation.detector_separates hM hw hV.1 hV.2.2.1 hq hC hGerm.1 hGerm.2.2.1 hReps hN hDet hProd
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨hi,hhi⟩ := KP.exists_successor (ZF.modelsKP hZF) zero
  obtain ⟨bits,hbits⟩ := KP.exists_successor (ZF.modelsKP hZF) hi
  obtain ⟨coords,hCoords⟩ := ForcingCohenCoordinates.exists_cartesian hM labels kappa
  obtain ⟨S,hS⟩ := ForcingCohenCoordinates.exists_cartesian hM coords bits
  have hNonempty := quotient_nonempty hM hC hq hGerm.1 hGerm.2.2.1
  obtain ⟨O,order,Psel,f,hCover,hOrder',hSelector⟩ := ConstructionGermConditionSelector.construction
    (D := V) (chain := chain) (H := group) (N := N) (B := bits) (C := coords) (lo := zero) (hi := hi) (det := det) (S := S) hM hChoice hw hindex.1.1 hNonempty
  refine ⟨group,quotient,projection,reps,N,X,det,J,hi,bits,coords,S,O,order,Psel,f,
    hGerm,hReps,hN,hNX,hDet,hSites,hSmall,hJI,hSep,hz,hhi,hbits,hCoords,hS,hCover,hOrder',hSelector,?_⟩
  intro p hp
  obtain ⟨r,hr',hpr,hGood⟩ := ConstructionGermGoodDense.good_dense hM hChoice hw hindex.1 hindex.2.1 hC hGerm.1 hGerm.2.2.1
    hDet hSep hNX hSites hSmall hJI hCoords hS hz hhi hbits hp
  obtain ⟨c,hc⟩ := hSelector.2.1.1.2 r ((hSelector.1 r).mpr ⟨hr',hGood⟩)
  exact ⟨r,c,hr',hpr,hc.1⟩

def resultFormula {m : Nat} (w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionGermCosets.resultFormula w D I mul q root chain group quotient projection) (.conj (ConstructionGermDetectors.representatives group quotient reps) (.conj (ConstructionGermDetectors.nonidentity w D chain quotient reps N) (.conj (ProjectSyntax.encode id (ForcingCohenCoordinates.cartesian N w X)) (.conj (ConstructionGermDetectors.detectors D I chain X reps det) (.conj (ConstructionGermDetectorSites.coversFormula w group det J) (.conj (ProjectSyntax.encode id (ForcingSupportSize.small J w)) (.conj (Project.Formula.subset (.bound J) (.bound I)) (.conj (ConstructionGermSeparation.separation w D chain group N det) (.conj (Project.Formula.isEmpty (.bound zero)) (.conj (Project.Formula.isSuccessor (.bound hi) (.bound zero)) (.conj (Project.Formula.isSuccessor (.bound bits) (.bound hi)) (.conj (ProjectSyntax.encode id (ForcingCohenCoordinates.cartesian I kappa coords)) (.conj (ProjectSyntax.encode id (ForcingCohenCoordinates.cartesian coords bits S)) (.conj (ConstructionGermPatternOrder.covers w N bits kappa O) (.conj (Project.Formula.isSetCodedWellOrder PureKuratowskiProject.convention (.bound order) (.bound O)) (.conj (ConstructionGermConditionSelector.selector w D chain group quotient N kappa coords bits zero hi det order S Psel f) (dense w S f))))))))))))))))))

interpret_project_formula resultFormula {m} (w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f) ↔ Result hM
  closed_with [ConstructionGermCosets.resultFormula_freeClosed, ConstructionGermDetectors.representatives_freeClosed,
    ConstructionGermDetectors.nonidentity_freeClosed, ProjectSyntax.freeClosed,
    ConstructionGermDetectors.detectors_freeClosed, ConstructionGermDetectorSites.coversFormula_freeClosed,
    Project.Formula.subset, ConstructionGermSeparation.separation_freeClosed, Project.Formula.isEmpty,
    Project.Formula.isSuccessor, ConstructionGermPatternOrder.covers_freeClosed,
    ConstructionGermConditionSelector.selector_freeClosed, dense_freeClosed]
  interpreted_with [ConstructionGermCosets.resultFormula_semantics hM,
    ConstructionGermDetectors.representatives_semantics hM, ConstructionGermDetectors.nonidentity_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingCohenCoordinates.cartesian_semantics (M := M), ConstructionGermDetectors.detectors_semantics hM,
    ConstructionGermDetectorSites.coversFormula_semantics hM, ForcingSupportSize.small_semantics (M := M),
    Project.Formula.satisfies_subset_iff, ConstructionGermSeparation.separation_semantics hM,
    Project.Formula.satisfies_isEmpty_iff, Project.Formula.satisfies_isSuccessor_iff,
    ConstructionGermPatternOrder.covers_semantics hM,
    Project.Formula.satisfies_isSetCodedWellOrder_iff (KuratowskiZF.interpretation hM),
    ConstructionGermConditionSelector.selector_semantics hM, dense_semantics hM]

/-- Source OrbitAssignments.selected_exists, using actual membership in the full
quotient. This is existential elimination, not a representative choice function. -/
theorem selected_exists (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f p : M.Carrier .set}
    (hR : Result hM w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f) (hp : Condition S w p)
    (hGood : ConstructionGermGoodDense.Good w D chain group quotient N kappa coords bits zero hi det p) :
    ∃ g c, (Project.FirstOrderSemantics.reduct M).mem g group ∧ ConstructionGermCosets.Class w D chain group g c ∧
      ConstructionGermSelected.Selected w D chain group quotient N kappa coords bits zero hi det order p c := by
  obtain ⟨hGerm,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSelector,_⟩ := hR
  obtain ⟨c,hc,_⟩ := hSelector.2.1.1.2 p ((hSelector.1 p).mpr ⟨hp,hGood⟩)
  obtain ⟨g,hg,hClass⟩ := (hGerm.2.2.1 c).mp (hSelector.2.1.2 p c hc)
  exact ⟨g,c,hg,hClass,((hSelector.2.2 p c).mp hc).2⟩

/-- Exact Good-density consumer for the fixed concrete output, without a new
countability or regularity hypothesis. -/
theorem good_dense (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f p : M.Carrier .set}
    (hR : Result hM w D I mul q root chain kappa zero group quotient projection reps N X det J hi bits coords S O order Psel f) (hp : Condition S w p) :
    ∃ r, Condition S w r ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset p r ∧
      ConstructionGermGoodDense.Good w D chain group quotient N kappa coords bits zero hi det r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSelector,hDense⟩ := hR
  obtain ⟨r,c,hr,hpr,hc⟩ := hDense p hp
  exact ⟨r,hr,hpr,((hSelector.2.2 r c).mp hc).2.1⟩

end PPAC.Migration.ConstructionConcreteSelector
