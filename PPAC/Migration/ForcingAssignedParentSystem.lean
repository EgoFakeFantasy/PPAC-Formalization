/- Shared root parents for the pinned ConcreteQuotients quotient-bijection route.
Construct the label system, complete candidate/vertex carriers, orbit quotient,
representatives and chains, then reuse the EXISTING whole-orbit parameter
constructor. Every generated object is an internal set; no assumed record family. -/
import PPAC.Migration.ForcingAssignedParameterConstruction
import PPAC.Migration.ForcingConcreteLabels

namespace PPAC.Migration.ForcingAssignedParentSystem
ppac_model M in_universe u
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

private def up {k : Nat} (j : Fin k) : Fin (k+12) := j.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

private def frame {α : Type u} {k : Nat} (env : Fin k → α)
    (vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains : α) : Fin (k+12) → α :=
  Fin.cases vertices (Fin.cases names (Fin.cases diagrams (Fin.cases objImage (Fin.cases objects (Fin.cases arrows (Fin.cases mapImage (Fin.cases maps (Fin.cases orbitQuotient (Fin.cases pr (Fin.cases reps (Fin.cases chains (env))))))))))))

def Parents (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero high : Fin k)
    (vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains records Codes Orders Ranks Selections Bounds Labels Tables Diagrams Germs Quotients Nonidentities Highs Detectors PatternOrders : M.Carrier .set) : Prop :=
  let localEnv := frame env vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains
  ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) diagrams ∧
  ForcingSupportSize.MapsTo diagrams objImage objects ∧
  ForcingLabelSystem.Objects (env (rho 0)) diagrams objects ∧
  ForcingEligibleMapFamily.Arrows (env (rho 0)) (env mul) diagrams arrows ∧
  ForcingSupportSize.MapsTo arrows mapImage maps ∧
  ForcingLabelSystem.Maps objects arrows maps ∧
  ForcingEligibleSystem.System (env (rho 0)) objects maps ∧
  ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) objects maps ∧
  ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) vertices ∧
  ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) names ∧
  ForcingSupportSize.MapsTo vertices orbitQuotient pr ∧
  ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) vertices orbitQuotient ∧
  ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) vertices pr ∧
  ConstructionGermDetectors.Representatives vertices orbitQuotient reps ∧
  ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) vertices orbitQuotient reps chains ∧
  ForcingOrbitParameterFamily.Family hM localEnv (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up zero) 1 (up high) 4 7 10 11 8 records ∧
  ForcingAssignedParameters.Projections (env high) orbitQuotient records reps chains Codes Orders Ranks Selections Bounds Labels Tables Diagrams Germs Quotients Nonidentities Highs Detectors PatternOrders ∧
  ForcingAssigned.Germs (env (rho 0)) (env I) (env mul) (env q) reps Germs

theorem construct (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history mark H C incoming base q A Hq labelMap top bit labels E bound zero high Q values groundTop seedMul seedUnit seedMark seedH seedC ordinalOne u seedK stageBound P outerF : Fin k)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w)
      (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hF : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hSmallD : ForcingSupportSize.Small (env (rho 0)) (env mu))
    (hSmall : ForcingSupportSize.Small (env w) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env K))
    (hRow : ConstructionTowerHistory.Row (env history) (env K) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C) (env incoming) (env base) (env K))
    (hLabelMap : ForcingConditionGraphs.FunctionOn (env K) (env labelMap))
    (hTop : ForcingWithTopCarrier.Empty (env top))
    (hLabels : ForcingLabelSet.LabelSet (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env labels))
    (hLabelBound : ForcingLabelBound.LabelBound (env (rho 6)) (env I) (env K) (env labelMap) (env top) (env bit) (env bound))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) (env bound))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hA : ForcingSupportedNames.Range (env (rho 0)) (env q) (env A))
    (hHq : ForcingLabelPermutations.Fixing (env G) (env A) (env Hq))
    (hE : ForcingSupportedNames.Supported (fun j => env (rho j)) (env Hq) (env E))
    (hctx : ConstructionSaturationIterationCases.Context hM (env w) (env Q) (env values) (env groundTop) (env w) (env seedMul) (env seedUnit) (env seedMark) (env seedH) (env seedC) (env zero) (env ordinalOne) (env u) (env seedK) (env mu) (env stageBound))
    (hrec : ConstructionSaturationIteration.Recursive hM (env w) (env Q) (env values) (env groundTop) (env w) (env seedMul) (env seedUnit) (env seedMark) (env seedH) (env seedC) (env zero) (env ordinalOne) (env seedK) (env mu) (env stageBound) (env stageBound) (env history))
    (hindex : ConstructionSaturationIndex.Data hM (env w) (env mu) (env K) (env stageBound))
    (hf : ConstructionTowerTransitions.Matrix (env stageBound) (env history) (env zero) (env P) (env outerF))
    (hHigh : (Project.FirstOrderSemantics.reduct M).SuccessorOf (env high) (env zero))
    (hBits : (Project.FirstOrderSemantics.reduct M).SuccessorOf (env B) (env high))
    (hCoords : ForcingCohenCoordinates.Cartesian (env I) (env K) (env (rho 1)))
    (hSpace : ForcingCohenCoordinates.Cartesian (env (rho 1)) (env B) (env (rho 2)))
    (hObject : ConstructionRoundFields.ObjectFields hM (env w) (env Q) (env values) (env groundTop) (env (rho 0)) (env mul) (env one) (env mark) (env H) (env C)) :
    ∃ vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains records Codes Orders Ranks Selections Bounds Labels Tables Diagrams Germs Quotients Nonidentities Highs Detectors PatternOrders,
      Parents hM env rho I K B w G F mul q bound labels E zero high vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains records Codes Orders Ranks Selections Bounds Labels Tables Diagrams Germs Quotients Nonidentities Highs Detectors PatternOrders := by
  obtain ⟨diagrams,objImage,objects,arrows,mapImage,maps,hDiagrams,hObj,hObjects,hArrows,hMaps,hMapFamily,hSystem⟩ :=
    ForcingLabelSystem.exists_system hM (env (rho 0)) (env I) (env mul)
  have hCommon := ForcingConcreteLabels.common_fibers hM hm hJ hDiagrams hObj hArrows hMaps hMapFamily hSystem
  obtain ⟨vertices,hVertices⟩ := ConstructionComponentCarrier.exists_carrier hM (env (rho 0)) (env I) (env mul) (env q)
  obtain ⟨names,hNames⟩ := ForcingPowerName.exists_candidates hM (fun j => env (rho j)) (env G) (env F) (env bound)
  obtain ⟨orbitQuotient,pr,hpr,hQuotient,hProjection⟩ :=
    ForcingOrbitQuotient.exists_quotient hM (env (rho 0)) (env I) (env mul) (env q) vertices
  obtain ⟨reps,hReps⟩ := ForcingOrbitRepresentatives.exists_representatives hM hChoice hm hq hVertices hQuotient
  have hQ := hctx.2.1
  have hR := hctx.2.2.1
  have huQ := (hQ (env u)).mpr ⟨env ordinalOne,env ordinalOne,hctx.2.2.2.1⟩
  have hCut := ConstructionRealCuts.principal_cut hM hw hQ huQ hctx.2.2.2.2.2.1
  obtain ⟨chains,hChains⟩ := ForcingOrbitChains.exists_family hM hChoice hw hQ hR hCut hObject hVertices hctx.2.2.2.2.2.2.2.1 hReps
  let localEnv : Fin (k+12) → M.Carrier .set := frame env vertices names diagrams objImage objects arrows mapImage maps orbitQuotient pr reps chains
  obtain ⟨records,Codes,Orders,Ranks,Selections,Bounds,Labels,Tables,Diagrams,Germs,Quotients,Nonidentities,Highs,Detectors,PatternOrders,hRecords,hProjections,hGerms⟩ :=
    ForcingAssignedParameterConstruction.construct hM hOrder hChoice localEnv (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up one) (up mu) (up history) (up mark) (up H) (up C) (up incoming) (up base) (up q) (up A) (up Hq) (up labelMap) (up top) (up bit) (up labels) (up E) (up bound) (up zero) 0 1 (up high) 2 3 4 7 (up Q) (up values) (up groundTop) (up seedMul) (up seedUnit) (up seedMark) (up seedH) (up seedC) (up ordinalOne) (up u) (up seedK) (up stageBound) (up P) (up outerF) 8 10 11
    hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hA hHq hE
    hVertices hDiagrams hObj hctx hrec hindex hf hHigh hBits hCoords hSpace hChains hReps.1.1
  exact ⟨vertices,names,diagrams,objImage,objects,arrows,mapImage,maps,orbitQuotient,pr,reps,chains,records,Codes,Orders,Ranks,Selections,Bounds,Labels,Tables,Diagrams,Germs,Quotients,Nonidentities,Highs,Detectors,PatternOrders,hDiagrams,hObj,hObjects,hArrows,hMaps,hMapFamily,hSystem,hCommon,hVertices,hNames,hpr,hQuotient,hProjection,hReps,hChains,hRecords,hProjections,hGerms⟩




end PPAC.Migration.ForcingAssignedParentSystem
