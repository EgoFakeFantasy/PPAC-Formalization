/- Pinned SaturatedMonoids.probes:72 and inclusion_afterRound.
Consume the actual reflected proper-stage request, the SAME selected complete
round, and its actual global final leg. All final divisor profiles and exact
pairwise intersections are transported by existing full conservative maps. -/
import PPAC.Migration.ConstructionSaturationProbeStage

namespace PPAC.Migration.ConstructionSaturationProbes
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid row_field)
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (function_input function_unique)
open ForcingDiagramOrder (Product)
open ConstructionProbePath (Path)
open ConstructionPersistentProfiles (ProbeProfile)
open ConstructionProbeCones (JoinProperty)
set_option maxRecDepth 8192

def Probes (w K N mul mark a b node : M.Carrier .set) : Prop :=
  ∃ Family, Injection K N Family ∧
    (∀ k p, PureKuratowski.PairMember M k p Family → ProbeProfile w N mul a b mark p node) ∧
    (∀ k l p q, PureKuratowski.PairMember M k p Family → PureKuratowski.PairMember M l q Family →
      k ≠ l → ∃ exit, Product mul a mark exit ∧ JoinProperty N mul p q exit)

theorem probes (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C B history F P zero one K mu kappa
      N mulN eN markN HN CN incoming base a b node : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hB : (Project.FirstOrderSemantics.reduct M).IsOrdinal B)
    (hV : Valid hM w Q R top D mul e mark H C B history)
    (hCover : ConstructionSaturationCover.Covered w history F kappa)
    (hF : ConstructionTowerTransitions.Matrix B history zero P F)
    (hk : (Project.FirstOrderSemantics.reduct M).mem kappa B)
    (hSelected : ∀ i j, (Project.FirstOrderSemantics.reduct M).mem i B →
      (Project.FirstOrderSemantics.reduct M).mem j B →
      (Project.FirstOrderSemantics.reduct M).SuccessorOf j i →
      ∃ raw, ConstructionSaturationIterationValidity.SelectedAt hM w Q R top zero one K mu history F i j raw)
    (hRow : Row history kappa N mulN eN markN HN CN incoming base kappa)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b N) (hne : b ≠ eN)
    (hPath : Path w N mulN eN zero a node) : Probes w K N mulN markN a b node := by
  obtain ⟨j,D0,mul0,e0,mark0,H0,C0,in0,base0,stageLeg,a0,b0,node0,
    hj,hRow0,hStageLeg,haStage,hbStage,hNodeStage,hPath0,hb0,hb0ne⟩ :=
      ConstructionSaturationProbeStage.probe_stage hM hw hB hV hCover hF hk hRow hb hne hPath
  have hjB := hB.transitive kappa hk j hj
  obtain ⟨s,hsB,hSucc,hBefore⟩ := ConstructionCompleteRound.successor_before_last hM hB hk hj
  obtain ⟨raw,Requests,Ds,ms,vs,as_,Ws,Vs,Is,bs,W,G,unitW,markW,HW,CW,NewOut,baseW,O,
    hSourceRow,hSuccessorRow,hPicked,hCandidate,hSavedPack,hOGlobal,hBaseComp⟩ :=
      hSelected j s hjB hsB hSucc
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
    ConstructionTowerHistory.row_unique hV.1.1 hRow0 hSourceRow
  obtain ⟨Requests',W',G',unitW',markW',HW',CW',O',hPack,hRequests,hObjW,hOMap,hOProfiles,
    hSmall,hProbes,hMergers,hBuilt⟩ := hCandidate
  obtain ⟨eqW,eqG,eqUnit,eqMark,eqH,eqC,eqO,eqRequests,_⟩ :=
    ConstructionRoundSelection.pack_injective hPack hSavedPack
  subst W' G' unitW' markW' HW' CW' O' Requests'
  obtain ⟨pairBN,hPairBN⟩ := KuratowskiZF.exists_code hM b0 node0
  obtain ⟨pairA,hPairA⟩ := KuratowskiZF.exists_code hM a0 pairBN
  obtain ⟨request,hCodeReq⟩ := KuratowskiZF.exists_code hM zero pairA
  have hCode : ConstructionRequestSchedule.ProbeCode zero a0 b0 node0 request :=
    ⟨pairA,pairBN,hCodeReq,hPairA,hPairBN⟩
  have hRequest := (hRequests request).mpr (Or.inl ⟨a0,b0,node0,hCode,hb0,hb0ne,hPath0⟩)
  obtain ⟨Family,hIndependent,hWitness⟩ := hProbes request a0 b0 node0 hRequest hCode
  obtain ⟨after,hAfterLeg⟩ := ConstructionTowerTransitions.leg_total (zero := zero) (i := s) hV.1
    (ConstructionTowerValidity.incoming_rows hM hV) hk
  have hAfterGlobal : Product F s kappa after := (hF.2.2 s kappa after).mpr ⟨hsB,hk,hAfterLeg⟩
  have hAfterIn := (ConstructionTowerTransitions.matrix_at hV.1 hF hsB hk hBefore
    (row_field 6 hRow)).mp hAfterGlobal
  have hAfterData := hV.2.2.1 s kappa W G unitW markW HW CW NewOut baseW N mulN eN markN HN CN incoming base after
    hsB hk hBefore hSuccessorRow hRow hAfterIn
  have hAfterMap := hAfterData.1
  have hAfterProfiles := hAfterData.2
  have hOIn := (ConstructionTowerTransitions.matrix_at hV.1 hF hjB hsB
    (Or.inl hSucc.predecessor_mem) (row_field 6 hSuccessorRow)).mp hOGlobal
  have hStageIn := (ConstructionTowerTransitions.matrix_at hV.1 hF hjB hk (Or.inl hj)
    (row_field 6 hRow)).mp hStageLeg
  have hComposition := hV.2.2.2.1 j s kappa NewOut incoming O after stageLeg
    hjB hsB hk (Or.inl hSucc.predecessor_mem) hBefore (row_field 6 hSuccessorRow)
    (row_field 6 hRow) hOIn hAfterIn hStageIn
  have hStageMap := (hV.2.2.1 j kappa D0 mul0 e0 mark0 H0 C0 in0 base0 N mulN eN markN HN CN incoming base stageLeg
    hjB hk (Or.inl hj) hRow0 hRow hStageIn).1.1.1.1
  have image_a {aW aN} (haW : PureKuratowski.PairMember M a0 aW O)
      (haN : PureKuratowski.PairMember M aW aN after) : aN = a :=
    function_unique hStageMap.1 ((hComposition a0 aN).mpr ⟨aW,haW,haN⟩) haStage
  have image_b {bW bN} (hbW : PureKuratowski.PairMember M b0 bW O)
      (hbN : PureKuratowski.PairMember M bW bN after) : bN = b :=
    function_unique hStageMap.1 ((hComposition b0 bN).mpr ⟨bW,hbW,hbN⟩) hbStage
  obtain ⟨finalFamily,hFinalMap,hFamilyComp⟩ := ConstructionProbeMappedPath.exists_node_map hM
    hIndependent.1.1 hAfterMap.1.1.1
  have hFinalInjection : Injection K N finalFamily := by
    refine ⟨hFinalMap,?_⟩
    intro k l p hkp hlp
    obtain ⟨x,hkx,hxp⟩ := (hFamilyComp k p).mp hkp
    obtain ⟨y,hly,hyp⟩ := (hFamilyComp l p).mp hlp
    have he := hAfterMap.1.1.2 x y p hxp hyp
    exact hIndependent.1.2 k l x hkx (he.symm ▸ hly)
  refine ⟨finalFamily,hFinalInjection,?_,?_⟩
  · intro k p hkp
    obtain ⟨pW,hkpW,hpWp⟩ := (hFamilyComp k p).mp hkp
    obtain ⟨aW,bW,mappedW,haW,hbW,hMapW,hProfileW⟩ := hWitness k pW hkpW
    obtain ⟨mappedN,aN,bN,dN,pN,hMapN,haN,hbN,hdN,hpN,hProfileN⟩ :=
      hAfterProfiles aW bW markW pW mappedW hProfileW
    have ea := image_a haW haN
    have eb := image_b hbW hbN
    have ed := function_unique hAfterMap.1.1.1.1 hdN hAfterMap.2.2.2.1
    have ep := function_unique hAfterMap.1.1.1.1 hpN hpWp
    subst aN; subst bN; subst dN; subst pN
    have hSameNode := ConstructionRequestMaps.node_map_unique hM hProfileN.2.2.2.2.1 hPath.1
      (ConstructionRoundFields.node_comp hComposition hMapW hMapN) hNodeStage
    exact hSameNode ▸ hProfileN
  · intro k l p q hkp hlq hkl
    obtain ⟨pW,hkpW,hpWp⟩ := (hFamilyComp k p).mp hkp
    obtain ⟨qW,hlqW,hqWq⟩ := (hFamilyComp l q).mp hlq
    obtain ⟨aW,exitW,haW,hExitProduct,hJoinW⟩ := hIndependent.2 k l pW qW hkpW hlqW hkl
    have haWmem := hOMap.1.1.1.2 a0 aW haW
    have hMarkWmem := hObjW.2.2.2.1
    obtain ⟨exit',hExit',hProduct'⟩ := (hObjW.1.2.1 aW haWmem).1 markW hMarkWmem
    have he := (hObjW.1.2.1 aW haWmem).2.1 markW exit' exitW hMarkWmem hProduct' hExitProduct
    have hExitW := he ▸ hExit'
    obtain ⟨aN,haN,_⟩ := hAfterMap.1.1.1.1.2 aW haWmem
    obtain ⟨exitN,hExitN,_⟩ := hAfterMap.1.1.1.1.2 exitW hExitW
    have ea := image_a haW haN
    have hProduct := hAfterMap.2.1 aW markW exitW aN markN exitN hExitProduct haN hAfterMap.2.2.2.1 hExitN
    have hJoin := hAfterMap.1.2.2.1 pW qW exitW p q exitN hpWp hqWq hExitN hJoinW
    exact ⟨exitN,ea ▸ hProduct,hJoin⟩

def AllProbes (w K zero history kappa : M.Carrier .set) : Prop :=
  ∀ N mul e mark H C incoming base a b node,
    Row history kappa N mul e mark H C incoming base kappa →
    (Project.FirstOrderSemantics.reduct M).mem b N → b ≠ e →
    Path w N mul e zero a node → Probes w K N mul mark a b node

def AllHistoriesProbes (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu kappa B : M.Carrier .set) : Prop :=
  ∀ history P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history →
    ConstructionTowerTransitions.Matrix B history zero P F → AllProbes w K zero history kappa

def ProbeTower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  ConstructionSaturationCover.CoveredTower hM w Q R top D mul e mark H C zero one u K mu kappa B ∧
    AllHistoriesProbes hM w Q R top D mul e mark H C zero one K mu kappa B

theorem tower_probes (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set}
    (hTower : ConstructionSaturationCover.CoveredTower hM w Q R top D mul e mark H C zero one u K mu kappa B) :
    ProbeTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  refine ⟨hTower,?_⟩
  intro history P F hRec hF N m v a W V incoming base a' b node hRow hb hne hPath
  have hCtx := hTower.1.2.1
  have hV := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).1
  exact probes hM hCtx.1 hTower.1.1.2.2.2.2.1 hV (hTower.2 history P F hRec hF) hF
    hTower.1.1.2.2.2.1.predecessor_mem
    (fun i j hi hj hs => ConstructionSaturationIterationValidity.map_succ_selected hM hOrder hChoice
      hCtx hRec hF hi hj hs) hRow hb hne hPath

theorem exists_probe_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : ForcingSupportSize.Small D mu) (hKSmall : ForcingSupportSize.Small K mu) (hOmegaOne : ConstructionSaturationIndex.OmegaOneLe hM w mu) :
    ∃ kappa B, ProbeTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationCover.exists_covered_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_probes hM hOrder hChoice hTower⟩



def probesF {m : Nat} (w K N mul mark a b node : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection (0 : Fin (m+1)) K.succ N.succ))
  (.conj (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin
  (m+1)).succ.succ (1 : Fin (m+3)) (0 : Fin (m+3)))) (ConstructionPersistentProfiles.probeProfile
  w.succ.succ.succ N.succ.succ.succ mul.succ.succ.succ a.succ.succ.succ b.succ.succ.succ mark.succ.succ.succ
  (0 : Fin (m+3)) node.succ.succ.succ)))) (.forallE (.forallE (.forallE (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+1)).succ.succ.succ.succ (3 : Fin (m+5)) (1 :
  Fin (m+5)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+1)).succ.succ.succ.succ
  (2 : Fin (m+5)) (0 : Fin (m+5)))) (.imp (.neg (Project.Formula.extensionalEq (.bound (3 : Fin (m+5)))
  (.bound (2 : Fin (m+5))))) (.existsE (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product
  mul.succ.succ.succ.succ.succ.succ a.succ.succ.succ.succ.succ.succ mark.succ.succ.succ.succ.succ.succ (0 :
  Fin (m+6)))) (ConstructionProbeCones.joinProperty N.succ.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ.succ (1 : Fin (m+5)).succ (0 : Fin (m+5)).succ (0 : Fin (m+6)))))))))))))))


def allProbes {m : Nat} (w K zero history kappa : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE
  (.forallE (.imp (ConstructionTowerHistory.row
  history.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  kappa.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (10 : Fin (m+11)) (9 : Fin (m+11)) (8 : Fin
  (m+11)) (7 : Fin (m+11)) (6 : Fin (m+11)) (5 : Fin (m+11)) (4 : Fin (m+11)) (3 : Fin (m+11))
  kappa.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) (.imp (.mem (.bound (1 : Fin (m+11)))
  (.bound (10 : Fin (m+11)))) (.imp (.neg (Project.Formula.extensionalEq (.bound (1 : Fin (m+11))) (.bound
  (8 : Fin (m+11))))) (.imp (ConstructionProbePath.path
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (10 : Fin (m+11)) (9 : Fin (m+11)) (8 : Fin
  (m+11)) zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (2 : Fin (m+11)) (0 : Fin (m+11)))
  (probesF w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (10 : Fin (m+11)) (9 : Fin (m+11)) (7 : Fin
  (m+11)) (2 : Fin (m+11)) (1 : Fin (m+11)) (0 : Fin (m+11))))))))))))))))))




end PPAC.Migration.ConstructionSaturationProbes
