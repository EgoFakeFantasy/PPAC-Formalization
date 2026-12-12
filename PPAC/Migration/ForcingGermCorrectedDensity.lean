/- Pinned OrbitAssignments.corrected_total/ corrected_onto.
Consume the actual concrete selector and the existing Preliminary density.
All moved conditions, labels, vertices and names are internal set witnesses. -/
import PPAC.Migration.ForcingGermCorrectedStable
import PPAC.Migration.ForcingGermDensity
import PPAC.Migration.ForcingLabelTransport
import PPAC.Migration.ConstructionConcreteSelector

namespace PPAC.Migration.ForcingGermCorrectedDensity
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingComponentFibers (VertexFiber)
open ConstructionComponentCofinal (EncodedCommon Chain)
open ForcingGermDensity (OrdinalCount)
open ForcingGermCorrected (Corrected corrected)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Actual label permutation on the actual fibers; no assumed fiber action. -/
model_theorem label_move (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q diagrams objImage objects S mapImage maps pi v V X Y x y : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one) (hp : Permutation I pi)
    ⟪diagramLabelMove⟫
    (hMapFamily : ForcingLabelSystem.Maps objects S maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hMove : ForcingComponentMove.Move D I mul q pi v V)
    (hX : VertexFiber D mul objects maps v X) (hY : VertexFiber D mul objects maps V Y)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x X) (hxy : PureKuratowski.PairMember M x y pi) :
    (Project.FirstOrderSemantics.reduct M).mem y Y := by
  obtain ⟨appImage,apps,hAppMap,hFamily⟩ := ForcingLabelTransport.exists_family hM hp hDiagrams hObj hObjects
  have hApps := ForcingLabelTransport.apps_of_family hp hObj hObjects hAppMap hFamily
  have hNatural := ForcingLabelTransport.natural_of_family hp hObj hObjects hMapFamily hFamily
  have hPres : ForcingReindexSystem.PreservesAvailability D mul pi objects maps objects maps apps :=
    fun _ _ _ _ _ _ _ _ hR hr hT ha hxy hn => ForcingReindexSystem.available_iff hM hm hp
      hDiagrams hObj hObj hS hMaps hMaps hSys hSys hAppMap hApps hNatural hR hr hT ha hxy hn
  obtain ⟨r,a,U,R,hv,hV,_,_,hComp⟩ := hMove
  obtain ⟨r0,a0,U0,Or,hv0,hr,hX⟩ := hX
  obtain ⟨er,ea,eU⟩ := ConstructionComponentCarrier.code_injective hv hv0
  subst r0; subst a0; subst U0
  obtain ⟨R0,a0,U0,OR,hV0,hR,hY⟩ := hY
  obtain ⟨er,ea,eU⟩ := ConstructionComponentCarrier.code_injective hV hV0
  subst R0; subst a0; subst U0
  obtain ⟨f,hf,hfData⟩ := hApps r R Or OR hComp hr hR
  obtain ⟨Of,hOf,_,hRestrict⟩ := ((hFamily r f).mp hf).2
  have eO := ForcingConditionGraphs.function_unique hObj.1 hr hOf
  subst Of
  have hxyf := (hRestrict x y).mpr ⟨hxy,((hX x).mp hx).1⟩
  exact (hY y).mpr ⟨hfData.1.1.2 x y hxyf,
    (ForcingReindexSystem.carrier_iff hPres hComp hr hR hf hxyf).mp ((hX x).mp hx).2⟩

/-- Source hcount: every actual inverse move of this condition, not every condition. -/
def InverseCounts (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup : Fin k) (d : M.Carrier .set) : Prop :=
  ∀ pi inv ac movedD, (Project.FirstOrderSemantics.reduct M).mem pi (env germGroup) →
    Permutation (env I) inv → ForcingConditionGraphs.InverseGraph pi inv →
    ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) inv ac →
    PureKuratowski.PairMember M d movedD ac →
    OrdinalCount hM env rho mul w top selection r labelSet movedD

def inverseCounts {k : Nat} (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) : Project.Formula 1 k :=
  let up : Fin k → Fin (k+4) := fun i => i.succ.succ.succ.succ
  .forallE (.forallE (.forallE (.forallE
    (.imp (.mem (.bound 3) (.bound (up germGroup)))
    (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.permutation (up I) 2))
    (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.inverseGraph 3 2))
    (.imp (ProjectSyntax.encode id (ForcingLocalTransport.cohenPart (up (rho 1)) (up (rho 2)) (up (rho 3)) 2 1))
    (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge 1 (up d) 0))
      (ForcingGermDensity.ordinalCount rho mul w top selection r labelSet up 0)))))))))

theorem inverseCounts_freeClosed {k : Nat} (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) :
    (inverseCounts rho I mul w top selection r labelSet germGroup d).FreeClosed := by
  simp -implicitDefEqProofs [inverseCounts,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
    ForcingGermDensity.ordinalCount_freeClosed]

theorem inverseCounts_semantics (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) k) (rho : Fin 7 → Fin k)
    (I mul w top selection r labelSet germGroup d : Fin k) :
    Project.Formula.satisfies env (inverseCounts rho I mul w top selection r labelSet germGroup d) ↔
      InverseCounts hM env.bound rho I mul w top selection r labelSet germGroup (env.bound d) := by
  simp only [inverseCounts,InverseCounts,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingConditionGraphs.permutation_semantics (M := M),ForcingConditionGraphs.inverseGraph_semantics (M := M),
    ForcingLocalTransport.cohenPart_semantics (M := M),KuratowskiZF.source_edge,
    ForcingGermDensity.ordinalCount_semantics hM]
  rfl

model_hypotheses assignedDensityTables :=
  (hRank : ForcingRawRank.Rank (env selection) (env rankBound))
  (hTable : ForcingOrdinalTable.Table hM (env labelSet) (env rankBound) (env tab))
  (hd : ForcingCohenConditions.Condition (env (rho 2)) (env w) (env d))

model_theorem corrected_total ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names vertex codes order ranks selection group r rootIndex rootU rootA rootH rankBound labelSet tab label d germGroup quotient projection reps nonidentity detectorDomain detector detectorSites high patternCarrier patternOrder selectorDomain selector diagrams objImage objects arrows mapImage maps : Fin k)
    ⟪assignedDiagramAndLabels⟫
    ⟪linkedCodeChain⟫
    ⟪rankedRootCodes⟫
    ⟪assignedDensityTables⟫
    (hCommon : EncodedCommon (env (rho 0)) (env I) (env mul) (env q) (env root) (env vertex))
    (hj : (Project.FirstOrderSemantics.reduct M).mem (env label) (env labelSet))
    ⟪ordinalSelectorResult⟫
    ⟪diagramFibers⟫
    (hCount : InverseCounts hM env rho I mul w top selection r labelSet germGroup (env d)) :
    ∃ e tau, ForcingCohenConditions.Condition (env (rho 2)) (env w) e ∧
      ForcingPowerName.Subset (env d) e ∧
      ForcingTailCodes.Entry (fun j => env (rho j)) (env G) (env F) (env bound) (env vertex) tau ∧
      Corrected hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder e (env vertex) (env label) tau := by
  obtain ⟨e,he,hde,hGood⟩ := ConstructionConcreteSelector.good_dense hM hResult hd
  obtain ⟨pi,cls,hpi,hClass,hSelected⟩ := ConstructionConcreteSelector.selected_exists hM hResult he hGood
  have hStab := (hResult.1.1 pi).mp hpi
  obtain ⟨inv,hInv,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hStab.1
  have hInvStab := ConstructionGermSeparation.stabilizes_inverse hM hq hStab hInv hInverse
  obtain ⟨act,hAct⟩ := ForcingProductFamily.exists_action hM hp hInv
  obtain ⟨forward,hForward⟩ := ForcingProductFamily.exists_action hM hp hStab.1
  obtain ⟨ac,hCohen⟩ := ForcingLocalTransport.part_of_action hAct
  obtain ⟨fc,hForwardCohen⟩ := ForcingLocalTransport.part_of_action hForward
  obtain ⟨oldD,oldE,hdd,hee,hOldDE,hOldE⟩ := ForcingLocalTransport.move_refinement hp.2.2.1 hCohen hd he hde
  obtain ⟨oldVertex,movedRoot,hMove,hMoveRoot,hRootCommon,hOldCommon⟩ :=
    ConstructionGermSeparation.move_in_component hM hm hJ hInvStab hCommon
  have hLabelI : (Project.FirstOrderSemantics.reduct M).mem (env label) (env I) := by
    obtain ⟨s,a,U,Os,hCode,hs,hFiber⟩ := hRootFiber
    obtain ⟨n,_,hn⟩ := (((hObjects s Os).mp hs).2 (env label)).mp ((hFiber (env label)).mp hj).1
    exact ((hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)).1.2 n (env label) hn
  obtain ⟨oldLabel,hLabel,_⟩ := hInv.1.1.2 (env label) hLabelI
  obtain ⟨oldFiber,hOldFiber⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj
    (ForcingComponentMove.target_vertex hMoveRoot)
  have hMovedLabel := label_move hM hm hInv hDiagrams hObj hObjects hArrows hMaps hMapFamily hSys hMoveRoot hRootFiber hOldFiber hj hLabel
  have hFiberEq := hFibers (env q) (env root) movedRoot (env labelSet) oldFiber hRootCommon hRootFiber hOldFiber
  have hOldLabel : (Project.FirstOrderSemantics.reduct M).mem oldLabel (env labelSet) := hFiberEq.symm ▸ hMovedLabel
  have hCountE : OrdinalCount hM env rho mul w top selection r labelSet oldE := by
    intro f hf hef
    exact hCount pi inv ac oldD hpi hInv hInverse hCohen hdd f hf (fun x hx => hef x (hOldDE x hx))
  obtain ⟨f,tau,hf,hef,hEntry,hPreliminary⟩ := ForcingGermDensity.total_at hM hChoice env rho w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq zero root vertices chain names codes order ranks selection group r rootIndex rootU rootA rootH labelSet (env rankBound) (env tab) oldVertex oldLabel oldE hw hMu hI hSmall hMergers hRow hm hJ hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hVertices hChain hCarrier hRoot hRootA hRootH hIncl hOrder hRanks hSelection hFamily hType hRank hTable hOldE hOldCommon hOldLabel hCountE
  have hReverse : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (hInverse y x).symm
  obtain ⟨g,hg,heg,hBackG⟩ := ForcingAssignmentInvariant.pull_refinement hp hInverse hCohen hForwardCohen hee hf hef
  have hBackMove := ForcingComponentMove.move_inverse hInv hReverse hMove
  obtain ⟨sigma,hTau⟩ := ForcingNameConjugacy.exists_action hM (ForcingProductFamily.action_permutation hForward).1 tau
  obtain ⟨conj,hConjPerm,hConj⟩ := ForcingConjugationGraph.exists_graph hM hG hStab.1 hInv hInverse
  have hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) (env I) (env K) (env B) (env w) (env G) (env F) (env mu) pi inv conj forward act :=
    ⟨hp,hG,hStab.1,hInv,hInverse,hConjPerm,hConj,hForward,hAct,hF⟩
  obtain ⟨_,_,hBound⟩ := ForcingGermCorrectedStable.label_support hM (fun j => env (rho j))
    hp hG hF hw hMu hLabelMap hTop hLabels hLabelBound
  obtain ⟨newEntry,hBackTau⟩ := ForcingStableAt.transport_entry hM hData hBound hBackMove hTau hEntry
  obtain ⟨hGerm,_,_,hX,hDet,_,_,_,_,hZero,hHigh,hBits,hCoords,hS,hCover,hWO,_,_⟩ := hResult
  have hSelectedG := ConstructionGermSelected.selected_mono hM hGerm.1 hDet.1 hX hCoords hS hK hCover hWO hZero hHigh hBits he hg heg hSelected
  exact ⟨g,sigma,hg,(fun x hx => heg x (hde x hx)),
    newEntry,
    pi,cls,hpi,hClass,hSelectedG,inv,act,ac,f,oldVertex,oldLabel,tau,
    hStab.1,hInv,hInverse,hAct,hCohen,hBackG,hMove,hLabel,hBackTau,hPreliminary⟩


end PPAC.Migration.ForcingGermCorrectedDensity
