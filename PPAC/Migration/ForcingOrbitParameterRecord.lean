/- Fixed OrbitAssignments.orbitChain/Assigned and ConcreteQuotients.component_selector_dense.
One internal record retains the SAME root, chain, code ranks, actual label fiber,
ordinal table and selector witnesses. Reuses three existing nine-field packs and
one existing triple code; no new codec, choice backend or proof kernel. -/
import PPAC.Migration.ForcingOrbitCodeParameters
import PPAC.Migration.ConstructionSelectorPresentation
import PPAC.Migration.ForcingComponentFibers

namespace PPAC.Migration.ForcingOrbitParameterRecord
ppac_model M in_universe u
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

def Record (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero root chain names high objects maps : Fin k)
    (output : M.Carrier .set) : Prop :=
  let up : Fin k → Fin (k+4) := fun j => j.succ.succ.succ.succ
  ∃ r index U labelSet codes order group support fixing ranks selection rankBound tab germGroup quotient projection reps N X detector J patternCarrier patternOrder selectorDomain selector packA packB packC,
    ConstructionRoundSelection.Pack (env root) (env chain) r index U labelSet codes order group packA ∧
    ConstructionRoundSelection.Pack support fixing ranks selection rankBound tab germGroup quotient projection packB ∧
    ConstructionRoundSelection.Pack reps N X detector J patternCarrier patternOrder selectorDomain selector packC ∧
    ConstructionComponentCarrier.Code output packA packB packC ∧
    ConstructionComponentCarrier.Code (env root) r index U ∧
    ForcingComponentFibers.VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) labelSet ∧
    ForcingOrbitCodeParameters.Data hM (Fin.cases labelSet (Fin.cases U (Fin.cases index (Fin.cases r env)))) (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up root) (up w) (up chain) (up names) 3 0 codes order group support fixing ranks selection rankBound tab ∧
    ConstructionConcreteSelector.Result hM (env w) (env (rho 0)) (env I) (env mul) (env q) (env root) (env chain) (env K) (env zero) germGroup quotient projection reps N X detector J (env high) (env B) (env (rho 1)) (env (rho 2)) patternCarrier patternOrder selectorDomain selector

def record {k n : Nat} (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero root chain names high objects maps : Fin k)
    (base : Fin k → Fin n) (output : Fin n) : Project.Formula 1 n :=
  let lift : Fin k → Fin (k+4) := fun j => j.succ.succ.succ.succ
  let up : Fin n → Fin (n+28) := fun j => j.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  let localMap : Fin (k+4) → Fin (n+28) := Fin.cases 24 (Fin.cases 25 (Fin.cases 26 (Fin.cases 27 (fun j => up (base j)))))
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE ((.conj (ConstructionRoundSelection.pack (up (base root)) (up (base chain)) 27 26 25 24 23 22 21 2)
    (.conj (ConstructionRoundSelection.pack 20 19 18 17 16 15 14 13 12 1)
    (.conj (ConstructionRoundSelection.pack 11 10 9 8 7 6 5 4 3 0)
    (.conj (ConstructionComponentCarrier.code (up output) 2 1 0)
    (.conj (ConstructionComponentCarrier.code (up (base root)) 27 26 25)
    (.conj (ForcingComponentFibers.vertexFiber (up (base (rho 0))) (up (base mul)) (up (base objects)) (up (base maps)) (up (base root)) 24)
    (.conj (ForcingOrbitCodeParameters.data (fun j => lift (rho j)) (lift I) (lift G) (lift F) (lift mul) (lift q) (lift bound) (lift labels) (lift E) (lift root) (lift w) (lift chain) (lift names) 3 0 localMap 23 22 21 20 19 18 17 16 15)
    (ConstructionConcreteSelector.resultFormula (up (base w)) (up (base (rho 0))) (up (base I)) (up (base mul)) (up (base q)) (up (base root)) (up (base chain)) (up (base K)) (up (base zero)) 14 13 12 11 10 9 8 7 (up (base high)) (up (base B)) (up (base (rho 1))) (up (base (rho 2))) 6 5 4 3))))))))))))))))))))))))))))))))))))

theorem record_freeClosed {k n : Nat} (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero root chain names high objects maps : Fin k)
    (base : Fin k → Fin n) (output : Fin n) :
    (record rho I K B w G F mul q bound labels E zero root chain names high objects maps base output).FreeClosed := by
  simp -implicitDefEqProofs [record,Definitional.Formula.FreeClosed,
    ConstructionRoundSelection.pack_freeClosed,ConstructionComponentCarrier.code_freeClosed,
    ForcingComponentFibers.vertexFiber_freeClosed,ForcingOrbitCodeParameters.data_freeClosed,
    ConstructionConcreteSelector.resultFormula_freeClosed]

theorem record_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n) (rho : Fin 7 → Fin k)
    (I K B w G F mul q bound labels E zero root chain names high objects maps : Fin k) (base : Fin k → Fin n) (output : Fin n) :
    Project.Formula.satisfies env (record rho I K B w G F mul q bound labels E zero root chain names high objects maps base output) ↔
      Record hM (fun j => env.bound (base j)) rho I K B w G F mul q bound labels E zero root chain names high objects maps (env.bound output) := by
  have hMap {m : Nat} (v : Fin m → M.Carrier .set) (g : Fin k → Fin m) (a b c d : Fin m) :
      (fun j : Fin (k+4) => v (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d g))) j)) =
      Fin.cases (v a) (Fin.cases (v b) (Fin.cases (v c) (Fin.cases (v d) (fun j => v (g j))))) := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) j
  simp only [record,Record,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    ConstructionRoundSelection.pack_semantics hM,ConstructionComponentCarrier.code_semantics hM,
    ForcingComponentFibers.vertexFiber_semantics hM,ForcingOrbitCodeParameters.data_semantics hM,
    ConstructionConcreteSelector.resultFormula_semantics hM,hMap]
  rfl

theorem construct (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history mark H C incoming base q A Hq labelMap top bit labels E bound zero root vertices chain names high diagrams objImage objects maps Q values groundTop seedMul seedUnit seedMark seedH seedC ordinalOne u seedK stageBound P outerF : Fin k)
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
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
    (hObj : ForcingSupportSize.MapsTo (env diagrams) (env objImage) (env objects))
    (hctx : ConstructionSaturationIterationCases.Context hM (env w) (env Q) (env values) (env groundTop) (env w) (env seedMul) (env seedUnit) (env seedMark) (env seedH) (env seedC) (env zero) (env ordinalOne) (env u) (env seedK) (env mu) (env stageBound))
    (hrec : ConstructionSaturationIteration.Recursive hM (env w) (env Q) (env values) (env groundTop) (env w) (env seedMul) (env seedUnit) (env seedMark) (env seedH) (env seedC) (env zero) (env ordinalOne) (env seedK) (env mu) (env stageBound) (env stageBound) (env history))
    (hindex : ConstructionSaturationIndex.Data hM (env w) (env mu) (env K) (env stageBound))
    (hf : ConstructionTowerTransitions.Matrix (env stageBound) (env history) (env zero) (env P) (env outerF))
    (hHigh : (Project.FirstOrderSemantics.reduct M).SuccessorOf (env high) (env zero))
    (hBits : (Project.FirstOrderSemantics.reduct M).SuccessorOf (env B) (env high))
    (hCoords : ForcingCohenCoordinates.Cartesian (env I) (env K) (env (rho 1)))
    (hSpace : ForcingCohenCoordinates.Cartesian (env (rho 1)) (env B) (env (rho 2))) :
    ∃ output, Record hM env rho I K B w G F mul q bound labels E zero root chain names high objects maps output := by
  have hRoot := (hVertices (env root)).mp (hChain.1.2 (env zero) (env root) hChain.2.1)
  obtain ⟨labelSet,hFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj hRoot
  obtain ⟨r,index,U,hRootCode,_⟩ := hRoot
  let other : Fin (k+4) → M.Carrier .set := Fin.cases labelSet (Fin.cases U (Fin.cases index (Fin.cases r env)))
  let up : Fin k → Fin (k+4) := fun j => j.succ.succ.succ.succ
  obtain ⟨codes,order,group,support,fixing,ranks,selection,rankBound,tab,hData⟩ :=
    ForcingOrbitCodeParameters.construct hM hChoice other (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up one) (up mu) (up history) (up K) (up mark) (up H) (up C) (up incoming) (up base) (up q) (up A) (up Hq) (up labelMap) (up top) (up bit) (up labels) (up E) (up bound) (up zero) (up root) (up vertices) (up chain) (up names) 3 2 1 0
      hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hA hHq hE hChain hRootCode
  obtain ⟨germGroup,quotient,projection,reps,N,X,detector,J,patternCarrier,patternOrder,selectorDomain,selector,hSelector⟩ :=
    ConstructionSelectorPresentation.construction_in_presentation hM hOrder hChoice
      hctx hrec hindex hf hRow hVertices hChain hq hHigh hBits hCoords hSpace
  obtain ⟨packA,hpackA⟩ := ConstructionRoundSelection.pack_exists hM (env root) (env chain) r index U labelSet codes order group
  obtain ⟨packB,hpackB⟩ := ConstructionRoundSelection.pack_exists hM support fixing ranks selection rankBound tab germGroup quotient projection
  obtain ⟨packC,hpackC⟩ := ConstructionRoundSelection.pack_exists hM reps N X detector J patternCarrier patternOrder selectorDomain selector
  obtain ⟨output,hOutput⟩ := ConstructionComponentCarrier.code_total hM packA packB packC
  exact ⟨output,r,index,U,labelSet,codes,order,group,support,fixing,ranks,selection,rankBound,tab,germGroup,quotient,projection,reps,N,X,detector,J,patternCarrier,patternOrder,selectorDomain,selector,packA,packB,packC,hpackA,hpackB,hpackC,hOutput,hRootCode,hFiber,hData,hSelector⟩


end PPAC.Migration.ForcingOrbitParameterRecord
