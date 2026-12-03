/- Fixed OrbitAssignments.Assigned: choose compatible auxiliary witnesses ONCE
for every orbit in the entire actual quotient. Bound actual record witnesses by
native Collection, then use existing set-function uniformization in the same L.
Every output retains the full concrete record; no external choice function. -/
import PPAC.Migration.ForcingOrbitParameterRecord
import PPAC.Migration.ForcingOrbitChains

namespace PPAC.Migration.ForcingOrbitParameterFamily
ppac_model M in_universe u
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

def At (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero names high objects maps reps chains : Fin k)
    (a output : M.Carrier .set) : Prop :=
  let up : Fin k → Fin (k+2) := fun j => j.succ.succ
  ∃ root chain, PureKuratowski.PairMember M a root (env reps) ∧
    PureKuratowski.PairMember M a chain (env chains) ∧
    ForcingOrbitParameterRecord.Record hM (Fin.cases chain (Fin.cases root env))
      (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up zero) 1 0 (up names) (up high) (up objects) (up maps) output

def atFormula {k n : Nat} (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero names high objects maps reps chains : Fin k)
    (base : Fin k → Fin n) (a output : Fin n) : Project.Formula 1 n :=
  let up : Fin k → Fin (k+2) := fun j => j.succ.succ
  let localMap : Fin (k+2) → Fin (n+2) := Fin.cases 0 (Fin.cases 1 (fun j => (base j).succ.succ))
  .existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge (base reps).succ.succ a.succ.succ 1))
    (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge (base chains).succ.succ a.succ.succ 0))
      (ForcingOrbitParameterRecord.record (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) (up zero) 1 0 (up names) (up high) (up objects) (up maps) localMap output.succ.succ))))

theorem atFormula_freeClosed {k n : Nat} (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero names high objects maps reps chains : Fin k)
    (base : Fin k → Fin n) (a output : Fin n) : (atFormula rho I K B w G F mul q bound labels E zero names high objects maps reps chains base a output).FreeClosed := by
  simp -implicitDefEqProofs [atFormula,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
    ForcingOrbitParameterRecord.record_freeClosed]

theorem atFormula_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n) (rho : Fin 7 → Fin k)
    (I K B w G F mul q bound labels E zero names high objects maps reps chains : Fin k) (base : Fin k → Fin n) (a output : Fin n) :
    Project.Formula.satisfies env (atFormula rho I K B w G F mul q bound labels E zero names high objects maps reps chains base a output) ↔
      At hM (fun j => env.bound (base j)) rho I K B w G F mul q bound labels E zero names high objects maps reps chains (env.bound a) (env.bound output) := by
  have hMap {m : Nat} (v : Fin m → M.Carrier .set) (g : Fin k → Fin m) (a b : Fin m) :
      (fun j : Fin (k+2) => v (Fin.cases a (Fin.cases b g) j)) =
      Fin.cases (v a) (Fin.cases (v b) (fun j => v (g j))) := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  simp only [atFormula,At,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),KuratowskiZF.source_edge,
    ForcingOrbitParameterRecord.record_semantics hM,hMap]
  rfl

def Family (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul q bound labels E zero names high objects maps reps chains orbitQuotient : Fin k)
    (graph : M.Carrier .set) : Prop :=
  ForcingConditionGraphs.FunctionOn (env orbitQuotient) graph ∧
    ∀ a output, PureKuratowski.PairMember M a output graph → At hM env rho I K B w G F mul q bound labels E zero names high objects maps reps chains a output

theorem construct (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I K B w G F mul one mu history mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names high diagrams objImage objects maps Q values groundTop seedMul seedUnit seedMark seedH seedC ordinalOne u seedK stageBound P outerF orbitQuotient reps chains : Fin k)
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
    (hSpace : ForcingCohenCoordinates.Cartesian (env (rho 1)) (env B) (env (rho 2)))
    (hChains : ForcingOrbitChains.Family (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env vertices) (env orbitQuotient) (env reps) (env chains)) : ∃ graph, Family hM env rho I K B w G F mul q bound labels E zero names high objects maps reps chains orbitQuotient graph := by
  let schema : Project.BinarySchema k := {
    body := atFormula rho I K B w G F mul q bound labels E zero names high objects maps reps chains (fun j => j.succ.succ) 1 0
    freeClosed := atFormula_freeClosed .. }
  let e : SetTheory.Env (Project.FirstOrderSemantics.reduct M) k := { bound := env, free := fun _ => env orbitQuotient }
  have he a output : schema.denote e a output ↔ At hM env rho I K B w G F mul q bound labels E zero names high objects maps reps chains a output := by
    exact atFormula_semantics hM ((e.push a).push output) rho I K B w G F mul q bound labels E zero names high objects maps reps chains (fun j => j.succ.succ) 1 0
  have ht : ∀ a, (Project.FirstOrderSemantics.reduct M).mem a (env orbitQuotient) → ∃ output, schema.denote e a output := by
    intro a ha
    obtain ⟨chain,hChainEdge,_⟩ := hChains.1.2 a ha
    obtain ⟨root,hRootEdge,hChain⟩ := hChains.2 a chain hChainEdge
    let other : Fin (k+2) → M.Carrier .set := Fin.cases chain (Fin.cases root env)
    let up : Fin k → Fin (k+2) := fun j => j.succ.succ
    obtain ⟨output,hRecord⟩ := ForcingOrbitParameterRecord.construct hM hOrder hChoice other (fun j => up (rho j))
      (up I) (up K) (up B) (up w) (up G) (up F) (up mul) (up one) (up mu) (up history) (up mark) (up H) (up C) (up incoming) (up base) (up q) (up A) (up Hq) (up labelMap) (up top) (up bit) (up labels) (up E) (up bound) (up zero) 1 (up vertices) 0 (up names) (up high) (up diagrams) (up objImage) (up objects) (up maps) (up Q) (up values) (up groundTop) (up seedMul) (up seedUnit) (up seedMark) (up seedH) (up seedC) (up ordinalOne) (up u) (up seedK) (up stageBound) (up P) (up outerF)
      hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound hq hA hHq hE hChain
      hVertices hDiagrams hObj hctx hrec hindex hf hHigh hBits hCoords hSpace
    exact ⟨output,(he a output).mpr ⟨root,chain,hRootEdge,hChainEdge,hRecord⟩⟩
  obtain ⟨boundSet,hBoundSet⟩ := ZF.collection_exists_d (ModelTransfer.project_models_iff.mp hM) schema e (env orbitQuotient) ht
  obtain ⟨graph,hFunction,hValue⟩ := ExistingSmallUnion.uniformize_formula_l (KuratowskiZF.interpretation hM)
    (ConstructionDirectedCardinality.models_zfc hM hChoice) schema e (X := env orbitQuotient) (Y := boundSet) hBoundSet
  exact ⟨graph,((ForcingSupportSize.native_mapsTo hM (env orbitQuotient) boundSet graph).mpr hFunction).1,
    fun a output hEdge => (he a output).mp (hValue a output hEdge)⟩



end PPAC.Migration.ForcingOrbitParameterFamily
