/- Pinned MonoidRounds.Round.fromBase_naturality/map_succ and the actual
successor case of ConstructionIteration. Keep EVERY old stage, its varying
carrier and full weighted conservative map. Consume the SAME chosen round
successor; collect the entire family of composites as an internal function.
This is the actual successor-map update, not the completed ordinal tower. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionRoundSelection
import PPAC.Migration.ConstructionDirectedCocone

namespace PPAC.Migration.ConstructionTowerSuccessor
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingConditionGraphs (FunctionOn function_unique)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionRoundFields
open ConstructionDirectedWeightData (WeightFamily Stable)
set_option maxRecDepth 8192

def Value (Domains K O W i out : M.Carrier .set) : Prop :=
  ∃ D ki, PureKuratowski.PairMember M i D Domains ∧ PureKuratowski.PairMember M i ki K ∧
    MapsTo D W out ∧ NodeMap ki O out

def Graph (J Domains K O W Out : M.Carrier .set) : Prop := ∀ i out,
  PureKuratowski.PairMember M i out Out ↔
    (Project.FirstOrderSemantics.reduct M).mem i J ∧ Value Domains K O W i out

def CompositeFamily (J K O Out : M.Carrier .set) : Prop := ∀ i ki out,
  (Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i ki K → PureKuratowski.PairMember M i out Out → NodeMap ki O out

/-- Full original Object.Hom fields at EVERY displayed old stage. -/
def FullLegs (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN : M.Carrier .set) : Prop :=
  FunctionOn J Domains ∧ FunctionOn J Muls ∧ FunctionOn J Units ∧ FunctionOn J Marks ∧
    FunctionOn J Heights ∧ FunctionOn J Costs ∧
    ∀ i D mul e mark H C ki, (Project.FirstOrderSemantics.reduct M).mem i J →
      PureKuratowski.PairMember M i D Domains → PureKuratowski.PairMember M i mul Muls →
      PureKuratowski.PairMember M i e Units → PureKuratowski.PairMember M i mark Marks →
      PureKuratowski.PairMember M i H Heights → PureKuratowski.PairMember M i C Costs →
      PureKuratowski.PairMember M i ki K → MapFields hM w Q D N mul mulN e eN mark markN H C HN CN ki

def ProfileLegs (w J Domains Muls K N mulN : M.Carrier .set) : Prop := ∀ i D mul ki,
  (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i D Domains →
    PureKuratowski.PairMember M i mul Muls → PureKuratowski.PairMember M i ki K →
      Profiles w D N mul mulN ki

def BaseNatural (J Origins K f : M.Carrier .set) : Prop := ∀ i fi ki,
  (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i fi Origins →
    PureKuratowski.PairMember M i ki K → NodeMap fi ki f

/-- If an old leg is the actual identity at the current stage, the new
transition is the SAME inclusion O, not an unspecified isomorphic map. -/
def SuccessorEquation (J K N O Out : M.Carrier .set) : Prop := ∀ i ki out,
  (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i ki K →
    ForcingConditionGraphs.IdentityGraph N ki → PureKuratowski.PairMember M i out Out → out = O

project_model value {m} (Domains K O W i out) ↔ Value
  atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap)]
  using [source_encoding, source_edge, project_source_rule ForcingSupportSize.mapsTo,
    ConstructionProbeMappedPathSyntax.nodeMap]


def graph {m : Nat} (J Domains K O W Out : Fin m) : Project.Formula 1 m :=
  project_from Graph {m} (J Domains K O W Out) atom_rules []

certify_project_model graph {m} (J Domains K O W Out) ↔ Graph
  using [object_iff, source_encoding, source_edge, value]


def compositeFamily {m : Nat} (J K O Out : Fin m) : Project.Formula 1 m :=
  project_from CompositeFamily {m} (J K O Out) atom_rules [
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap)]

certify_project_model compositeFamily {m} (J K O Out) ↔ CompositeFamily
  using [source_encoding, source_edge, ConstructionProbeMappedPathSyntax.nodeMap]


def fullLegs {m : Nat} (w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN : Fin m) : Project.Formula 1 m :=
  project_from FullLegs {m} (w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN) atom_rules [
    FunctionOn ↦ (ProjectSyntax.encode id (Source.SetLanguage.functionOn coord[0] coord[1])),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields)]

certify_project_model fullLegs {m} (w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN) ↔ FullLegs hM
  using [source_encoding, source_edge, project_source_rule ForcingConditionGraphs.functionOn,
    ConstructionRoundStepSyntax.mapFields]


def profileLegs {m : Nat} (w J Domains Muls K N mulN : Fin m) : Project.Formula 1 m :=
  project_from ProfileLegs {m} (w J Domains Muls K N mulN) atom_rules [Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]

certify_project_model profileLegs {m} (w J Domains Muls K N mulN) ↔ ProfileLegs
  using [source_encoding, source_edge, ConstructionRoundStepSyntax.profiles]


def baseNatural {m : Nat} (J Origins K f : Fin m) : Project.Formula 1 m :=
  project_from BaseNatural {m} (J Origins K f) atom_rules [
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap)]

certify_project_model baseNatural {m} (J Origins K f) ↔ BaseNatural
  using [source_encoding, source_edge, ConstructionProbeMappedPathSyntax.nodeMap]


def successorEquation {m : Nat} (J K N O Out : Fin m) : Project.Formula 1 m :=
  project_from SuccessorEquation {m} (J K N O Out) atom_rules []

certify_project_model successorEquation {m} (J K N O Out) ↔ SuccessorEquation
  using [source_encoding, source_edge, project_source_rule ForcingConditionGraphs.identityGraph, extensional_eq]


theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {J Domains K O W i x y : M.Carrier .set}
    (hD : FunctionOn J Domains) (hK : FunctionOn J K)
    (hx : Value Domains K O W i x) (hy : Value Domains K O W i y) : x = y := by
  obtain ⟨D,ki,hD0,hk,hx,hcx⟩ := hx
  obtain ⟨D',ki',hD1,hk',hy,hcy⟩ := hy
  have hd := function_unique hD hD0 hD1
  have hkEq := function_unique hK hk hk'
  subst D'; subst ki'
  exact SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((ForcingSupportSize.native_mapsTo hM D W x).mp hx).1.1
    ((ForcingSupportSize.native_mapsTo hM D W y).mp hy).1.1
    (fun a b => (hcx a b).trans (hcy a b).symm)

theorem exists_family (hM : FirstOrder.Theory.Models M nativeZF)
    {J Domains K N O W : M.Carrier .set}
    (hD : FunctionOn J Domains) (hK : WeightFamily J Domains N K) (hO : MapsTo N W O) :
    ∃ Out, Graph J Domains K O W Out ∧ WeightFamily J Domains W Out ∧ CompositeFamily J K O Out ∧
      ∀ other, FunctionOn J other → Graph J Domains K O W other → other = Out := by
  let schema : Project.BinarySchema 4 := {
    body := value 2 3 4 5 1 0
    freeClosed := value_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 4 := {
    bound := Fin.cases Domains (Fin.cases K (Fin.cases O (fun _ => W)))
    free := fun _ => J }
  have he (i out) : schema.denote env i out ↔ Value Domains K O W i out :=
    value_semantics hM ((env.push i).push out) 2 3 4 5 1 0
  have ht : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → ∃ out, schema.denote env i out := by
    intro i hi
    obtain ⟨D,hDi,_⟩ := hD.2 i hi
    obtain ⟨ki,hki,_⟩ := hK.1.2 i hi
    obtain ⟨out,hm,hc⟩ := ConstructionProbeMappedPath.exists_node_map hM (hK.2 i D ki hi hDi hki) hO
    exact ⟨out,(he i out).mpr ⟨D,ki,hDi,hki,hm,hc⟩⟩
  have hu : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → ∀ x y,
      schema.denote env i x → schema.denote env i y → x = y :=
    fun _ _ _ _ hx hy => value_unique hM hD hK.1 ((he _ _).mp hx) ((he _ _).mp hy)
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨A,hA⟩ := ZF.exists_functionalImageOn hZF schema env J ht hu
  obtain ⟨Out,hOut,hG⟩ := ZF.exists_setFunctionFromTo_of_denote hZF (KuratowskiZF.interpretation hM)
    schema env ht hu (fun i out hi hv => (hA out).mpr ⟨i,hi,hv⟩)
  have hFn := ((ForcingSupportSize.native_mapsTo hM J A Out).mpr hOut).1
  have hGraph : Graph J Domains K O W Out :=
    fun i out => (hG i out).trans (and_congr_right fun _ => he i out)
  refine ⟨Out,hGraph,⟨hFn,?_⟩,?_,?_⟩
  · intro i D out _ hDi hout
    obtain ⟨_,D',ki,hDi',_,hMaps,_⟩ := (hGraph i out).mp hout
    exact (function_unique hD hDi' hDi) ▸ hMaps
  · intro i ki out _ hki hout
    obtain ⟨_,D,ki',_,hki',_,hc⟩ := (hGraph i out).mp hout
    exact (function_unique hK.1 hki' hki) ▸ hc
  · intro other hOther hGraphOther
    have hmOther : MapsTo J A other := ⟨hOther,fun i out hout => (hA out).mpr
      ⟨i,((hGraphOther i out).mp hout).1,(he i out).mpr ((hGraphOther i out).mp hout).2⟩⟩
    exact SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
      ((ForcingSupportSize.native_mapsTo hM J A other).mp hmOther).1.1 hOut.1.1
      (fun i out => (hGraphOther i out).trans (hGraph i out).symm)

theorem stable_comp {J E Domains F K N O Out : M.Carrier .set}
    (hK : WeightFamily J Domains N K) (hs : Stable J E Domains F K)
    (hc : CompositeFamily J K O Out) : Stable J E Domains F Out := by
  intro i j x y r outi outj hij hxy hi hj hxr
  obtain ⟨ki,hki,_⟩ := hK.1.2 i hxy.1.1
  obtain ⟨kj,hkj,_⟩ := hK.1.2 j hxy.2.1.1
  obtain ⟨mid,hxm,hmr⟩ := ((hc i ki outi hxy.1.1 hki hi) x r).mp hxr
  exact ((hc j kj outj hxy.2.1.1 hkj hj) y r).mpr
    ⟨mid,hs i j x y mid ki kj hij hxy hki hkj hxm,hmr⟩

theorem full_legs_comp (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN
      O W G unitW markW HL LC Out : M.Carrier .set}
    (hN : ForcingDiagramPoset.LeftCancelMonoid N mulN eN)
    (hW : ForcingDiagramPoset.LeftCancelMonoid W G unitW)
    (hK : WeightFamily J Domains N K) (hOut : WeightFamily J Domains W Out)
    (hc : CompositeFamily J K O Out)
    (hFull : FullLegs hM w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN)
    (hO : MapFields hM w Q N W mulN G eN unitW markN markW HN CN HL LC O) :
    FullLegs hM w Q J Domains Muls Units Marks Heights Costs Out W G unitW markW HL LC := by
  obtain ⟨hD,hm,hu,ha,hh,hhc,hLegs⟩ := hFull
  refine ⟨hD,hm,hu,ha,hh,hhc,?_⟩
  intro i D mul e mark H C out hi hDi hMul hUnit hMark hH hC hout
  obtain ⟨ki,hki,_⟩ := hK.1.2 i hi
  exact map_comp hM hN hW (hLegs i D mul e mark H C ki hi hDi hMul hUnit hMark hH hC hki)
    hO (hOut.2 i D out hi hDi hout) (hc i ki out hi hki hout)

theorem profile_legs_comp {w J Domains Muls K N mulN O W G Out : M.Carrier .set}
    (hK : WeightFamily J Domains N K) (hc : CompositeFamily J K O Out)
    (hOld : ProfileLegs w J Domains Muls K N mulN) (hO : Profiles w N W mulN G O) :
    ProfileLegs w J Domains Muls Out W G := by
  intro i D mul out hi hD hm hout
  obtain ⟨ki,hki,_⟩ := hK.1.2 i hi
  exact profiles_comp (hc i ki out hi hki hout) (hOld i D mul ki hi hD hm hki) hO

theorem base_natural_comp {J Origins K O f baseW Out : M.Carrier .set}
    (hK : FunctionOn J K)
    (hc : CompositeFamily J K O Out) (hOld : BaseNatural J Origins K f)
    (hBase : NodeMap f O baseW) : BaseNatural J Origins Out baseW := by
  intro i fi out hi hfi hout
  obtain ⟨ki,hki,_⟩ := hK.2 i hi
  exact node_comp (hc i ki out hi hki hout) (hOld i fi ki hi hfi hki) hBase

theorem successor_equation (hM : FirstOrder.Theory.Models M nativeZF)
    {J Domains K N O W Out : M.Carrier .set}
    (hD : FunctionOn J Domains) (hOut : WeightFamily J Domains W Out)
    (hc : CompositeFamily J K O Out) (hO : MapsTo N W O) :
    SuccessorEquation J K N O Out := by
  intro i ki out hi hki hId hout
  obtain ⟨D,hDi,_⟩ := hD.2 i hi
  have hm := hOut.2 i D out hi hDi hout
  have hComp := hc i ki out hi hki hout
  apply SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((ForcingSupportSize.native_mapsTo hM D W out).mp hm).1.1
    ((ForcingSupportSize.native_mapsTo hM N W O).mp hO).1.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z,hxz,hzy⟩ := (hComp x y).mp hxy
    exact ((hId x z).mp hxz).2.symm ▸ hzy
  · intro hxy
    exact (hComp x y).mpr ⟨x,(hId x x).mpr ⟨ForcingConditionGraphs.function_input hO.1 hxy,rfl⟩,hxy⟩


/-- SAME selected successor plus the ACTUAL new family of ALL old legs.
The final graph-uniqueness clause rules out an arbitrary supplied family. -/
def Extended (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins output : M.Carrier .set) : Prop :=
  ConstructionRoundSelection.Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output ∧
    ∃ W G unitW markW HL LC O baseW roots Out,
      ConstructionRoundSelection.Pack W G unitW markW HL LC O baseW roots output ∧
      ConstructionRoundStep.Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW ∧
      ConstructionRoundSelection.Done w D mul zero one request W G markW O baseW roots ∧
      Graph J Domains K O W Out ∧ WeightFamily J Domains W Out ∧ CompositeFamily J K O Out ∧
      Stable J E Domains F Out ∧
      FullLegs hM w Q J Domains Muls Units Marks Heights Costs Out W G unitW markW HL LC ∧
      ProfileLegs w J Domains Muls Out W G ∧ BaseNatural J Origins Out baseW ∧
      SuccessorEquation J K N O Out ∧
      (∀ other, FunctionOn J other → Graph J Domains K O W other → other = Out) ∧
      ConstructionRoundSource.Provenance hM w zero one request N mulN eN markN f W G unitW O roots

model_theorem extended_unique ⟪constructibleOrderModel⟫
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins x y : M.Carrier .set}
    (hx : Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins x)
    (hy : Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins y) : x = y :=
  ConstructionRoundSelection.picked_unique hM hOrder hx.1 hy.1

model_theorem exists_extended ⟪constructibleOrderModel⟫
    {w Q R top zero one u D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins : M.Carrier .set}
    ⟪omegaWithZero⟫
    (hQ : ConstructionFractionOrder.Carrier w Q) (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hu : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (htop : ConstructionRealCuts.Principal hM w Q u top)
    (hObjD : ObjectFields hM w Q R top D mul e mark H C)
    (hObjN : ObjectFields hM w Q R top N mulN eN markN HN CN)
    (hf : MapFields hM w Q D N mul mulN e eN mark markN H C HN CN f)
    (hq : ConstructionRequestSchedule.Request w D mul e zero one request)
    (hK : WeightFamily J Domains N K) (hStable : Stable J E Domains F K)
    (hFull : FullLegs hM w Q J Domains Muls Units Marks Heights Costs K N mulN eN markN HN CN)
    (hProfiles : ProfileLegs w J Domains Muls K N mulN)
    (hNatural : BaseNatural J Origins K f) :
    ∃ output, Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins output ∧
      ∀ other, Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
        J E Domains F Muls Units Marks Heights Costs K Origins other → other = output := by
  obtain ⟨output,hPick,_⟩ := ConstructionRoundSelection.picked_total hM hOrder
    w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
  obtain ⟨W,G,unitW,markW,HL,LC,O,baseW,roots,hPack,hStep,hDone,hSource⟩ :=
    ConstructionRoundSelection.picked_is_candidate hM
      (ConstructionRoundSelection.candidate_exists hM hw hz hzw hQ hR hu hone htop hObjD hObjN hf hq) hPick
  have hMapO := hStep.1.2.1
  have hObjW := hStep.1.1
  obtain ⟨Out,hGraph,hOut,hComp,hUnique⟩ := exists_family hM hFull.1 hK hMapO.1.1.1
  have hExtended : Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins output :=
    ⟨hPick,W,G,unitW,markW,HL,LC,O,baseW,roots,Out,hPack,hStep,hDone,hGraph,hOut,hComp,
      stable_comp hK hStable hComp,
      full_legs_comp hM hObjN.1 hObjW.1 hK hOut hComp hFull hMapO,
      profile_legs_comp hK hComp hProfiles hStep.1.2.2.2.2.1,
      base_natural_comp hK.1 hComp hNatural hStep.2.1,
      successor_equation hM hFull.1 hOut hComp hMapO.1.1.1,hUnique,hSource⟩
  exact ⟨output,hExtended,fun other hOther => extended_unique hM hOrder hOther hExtended⟩


project_model extended {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins output) ↔ Extended hM
  atom_rules [
    Step ↦ (model_args% ConstructionRoundStepSyntax.step),
    FunctionOn ↦ (ProjectSyntax.encode id (Source.SetLanguage.functionOn coord[0] coord[1]))]
  using [source_encoding, ConstructionRoundSelection.picked, ConstructionRoundSelection.pack,
    ConstructionRoundStepSyntax.step, ConstructionRoundSelection.done, graph,
    ConstructionDirectedWeightData.weightFamily, compositeFamily, ConstructionDirectedWeightData.stable,
    fullLegs, profileLegs, baseNatural, successorEquation,
    project_source_rule ForcingConditionGraphs.functionOn, extensional_eq, ConstructionRoundSource.provenance]


def successorSentence : Project.Sentence where
  formula := (Project.Formula.forallClosure 32 (.imp (Project.Formula.isOmega (.bound (0 : Fin 32))) (.imp
    (Project.Formula.isEmpty (.bound (4 : Fin 32))) (.imp (.mem (.bound (4 : Fin 32)) (.bound (0 : Fin 32)))
    (.imp (ConstructionFractionOrder.carrier (0 : Fin 32) (1 : Fin 32)) (.imp
    (ConstructionRealCuts.cutCarrier (0 : Fin 32) (1 : Fin 32) (2 : Fin 32)) (.imp
    (ConstructionFractionOrder.coordinates (0 : Fin 32) (31 : Fin 32) (5 : Fin 32) (5 : Fin 32)) (.imp
    (Project.Formula.isOrdinalOne (.bound (5 : Fin 32))) (.imp (ConstructionRealCuts.principal (0 : Fin 32)
    (1 : Fin 32) (31 : Fin 32) (3 : Fin 32)) (.imp (ConstructionRoundStepSyntax.objectFields (0 : Fin 32) (1
    : Fin 32) (2 : Fin 32) (3 : Fin 32) (6 : Fin 32) (7 : Fin 32) (8 : Fin 32) (9 : Fin 32) (10 : Fin 32)
    (11 : Fin 32)) (.imp (ConstructionRoundStepSyntax.objectFields (0 : Fin 32) (1 : Fin 32) (2 : Fin 32) (3
    : Fin 32) (12 : Fin 32) (13 : Fin 32) (14 : Fin 32) (15 : Fin 32) (16 : Fin 32) (17 : Fin 32)) (.imp
    (ConstructionRoundStepSyntax.mapFields (0 : Fin 32) (1 : Fin 32) (6 : Fin 32) (12 : Fin 32) (7 : Fin 32)
    (13 : Fin 32) (8 : Fin 32) (14 : Fin 32) (9 : Fin 32) (15 : Fin 32) (10 : Fin 32) (11 : Fin 32) (16 :
    Fin 32) (17 : Fin 32) (18 : Fin 32)) (.imp (ConstructionRequestSchedule.request (0 : Fin 32) (6 : Fin
    32) (7 : Fin 32) (8 : Fin 32) (4 : Fin 32) (5 : Fin 32) (19 : Fin 32)) (.imp
    (ConstructionDirectedWeightData.weightFamily (20 : Fin 32) (22 : Fin 32) (12 : Fin 32) (29 : Fin 32))
    (.imp (ConstructionDirectedWeightData.stable (20 : Fin 32) (21 : Fin 32) (22 : Fin 32) (23 : Fin 32) (29
    : Fin 32)) (.imp (fullLegs (0 : Fin 32) (1 : Fin 32) (20 : Fin 32) (22 : Fin 32) (24 : Fin 32) (25 : Fin
    32) (26 : Fin 32) (27 : Fin 32) (28 : Fin 32) (29 : Fin 32) (12 : Fin 32) (13 : Fin 32) (14 : Fin 32)
    (15 : Fin 32) (16 : Fin 32) (17 : Fin 32)) (.imp (profileLegs (0 : Fin 32) (20 : Fin 32) (22 : Fin 32)
    (24 : Fin 32) (29 : Fin 32) (12 : Fin 32) (13 : Fin 32)) (.imp (baseNatural (20 : Fin 32) (30 : Fin 32)
    (29 : Fin 32) (18 : Fin 32)) (.existsE (.conj (extended (0 : Fin 32).succ (1 : Fin 32).succ (2 : Fin
    32).succ (3 : Fin 32).succ (4 : Fin 32).succ (5 : Fin 32).succ (6 : Fin 32).succ (7 : Fin 32).succ (8 :
    Fin 32).succ (9 : Fin 32).succ (10 : Fin 32).succ (11 : Fin 32).succ (12 : Fin 32).succ (13 : Fin
    32).succ (14 : Fin 32).succ (15 : Fin 32).succ (16 : Fin 32).succ (17 : Fin 32).succ (18 : Fin 32).succ
    (19 : Fin 32).succ (20 : Fin 32).succ (21 : Fin 32).succ (22 : Fin 32).succ (23 : Fin 32).succ (24 : Fin
    32).succ (25 : Fin 32).succ (26 : Fin 32).succ (27 : Fin 32).succ (28 : Fin 32).succ (29 : Fin 32).succ
    (30 : Fin 32).succ (0 : Fin 33)) (.forallE (.imp (extended (0 : Fin 32).succ.succ (1 : Fin 32).succ.succ
    (2 : Fin 32).succ.succ (3 : Fin 32).succ.succ (4 : Fin 32).succ.succ (5 : Fin 32).succ.succ (6 : Fin
    32).succ.succ (7 : Fin 32).succ.succ (8 : Fin 32).succ.succ (9 : Fin 32).succ.succ (10 : Fin
    32).succ.succ (11 : Fin 32).succ.succ (12 : Fin 32).succ.succ (13 : Fin 32).succ.succ (14 : Fin
    32).succ.succ (15 : Fin 32).succ.succ (16 : Fin 32).succ.succ (17 : Fin 32).succ.succ (18 : Fin
    32).succ.succ (19 : Fin 32).succ.succ (20 : Fin 32).succ.succ (21 : Fin 32).succ.succ (22 : Fin
    32).succ.succ (23 : Fin 32).succ.succ (24 : Fin 32).succ.succ (25 : Fin 32).succ.succ (26 : Fin
    32).succ.succ (27 : Fin 32).succ.succ (28 : Fin 32).succ.succ (29 : Fin 32).succ.succ (30 : Fin
    32).succ.succ (0 : Fin 34)) (Project.Formula.extensionalEq (.bound (0 : Fin 34)) (.bound (0 : Fin
    33).succ))))))))))))))))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,
      Project.Formula.isOmega,Project.Formula.isEmpty,Project.Formula.isOrdinalOne,Project.Formula.extensionalEq,
      ConstructionFractionOrder.carrier_freeClosed,ConstructionRealCuts.cutCarrier_freeClosed,
      ConstructionFractionOrder.coordinates_freeClosed,ConstructionRealCuts.principal_freeClosed,
      ConstructionRoundStepSyntax.objectFields_freeClosed,ConstructionRoundStepSyntax.mapFields_freeClosed,
      ConstructionRequestSchedule.request_freeClosed,ConstructionDirectedWeightData.weightFamily_freeClosed,
      ConstructionDirectedWeightData.stable_freeClosed,fullLegs_freeClosed,profileLegs_freeClosed,
      baseNatural_freeClosed,extended_freeClosed]


/-- Add exactly the new internal ordinal index and its OWN identity leg.
The original native IsSequenceOfLength.exists_append is reused unchanged. -/
def SelfExtension (J next Domains Out W identity NewDomains NewOut : M.Carrier .set) : Prop :=
  FunctionOn next NewDomains ∧ FunctionOn next NewOut ∧ MapsTo W W identity ∧
    ForcingConditionGraphs.IdentityGraph W identity ∧
    (∀ i D, PureKuratowski.PairMember M i D NewDomains ↔
      PureKuratowski.PairMember M i D Domains ∨ (i = J ∧ D = W)) ∧
    (∀ i ki, PureKuratowski.PairMember M i ki NewOut ↔
      PureKuratowski.PairMember M i ki Out ∨ (i = J ∧ ki = identity)) ∧
    WeightFamily next NewDomains W NewOut

theorem exists_self_extension (hM : FirstOrder.Theory.Models M nativeZF)
    {J next Domains Out W : M.Carrier .set}
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hNext : (Project.FirstOrderSemantics.reduct M).IsOrdinal next)
    (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf next J)
    (hD : FunctionOn J Domains) (hOut : WeightFamily J Domains W Out) :
    ∃ identity NewDomains NewOut, SelfExtension J next Domains Out W identity NewDomains NewOut := by
  let rawM := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have toSeq (f) (hf : FunctionOn J f) : rawM.IsSequenceOfLength I f J := by
    refine ⟨hJ,⟨?_,?_⟩,?_⟩
    · intro row hrow
      obtain ⟨x,y,_,hc⟩ := hf.1 row hrow
      exact ⟨x,y,hc⟩
    · intro x y z hy hz
      exact function_unique hf hy hz
    · intro x
      constructor
      · intro hx
        obtain ⟨y,hy,_⟩ := hf.2 x hx
        exact ⟨y,hy⟩
      · rintro ⟨y,hy⟩
        exact ForcingConditionGraphs.function_input hf hy
  have fromSeq {S V} (h : rawM.IsSequenceOfLength I V S) : FunctionOn S V := by
    constructor
    · intro row hrow
      obtain ⟨x,y,hc⟩ := h.2.1.1 row hrow
      exact ⟨x,y,(h.2.2 x).mpr ⟨y,row,hc,hrow⟩,hc⟩
    · intro x hx
      obtain ⟨y,hy⟩ := (h.2.2 x).mp hx
      exact ⟨y,hy,fun z hz => h.2.1.2 x z y hz hy⟩
  obtain ⟨identity,hId,hIdGraph⟩ := ForcingConditionGraphs.exists_identity hM W
  obtain ⟨NewDomains,hDomains,hDG⟩ := Structure.IsSequenceOfLength.exists_append
    (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) I (value := W) (toSeq Domains hD) hNext hSucc
  obtain ⟨NewOut,hNewOut,hOG⟩ := Structure.IsSequenceOfLength.exists_append
    (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) I (value := identity) (toSeq Out hOut.1) hNext hSucc
  refine ⟨identity,NewDomains,NewOut,fromSeq hDomains,fromSeq hNewOut,hId.1,hIdGraph,hDG,hOG,
    ⟨fromSeq hNewOut,?_⟩⟩
  intro i D ki _ hDi hki
  rcases (hDG i D).mp hDi with hOldD | ⟨rfl,rfl⟩
  · rcases (hOG i ki).mp hki with hOldK | ⟨rfl,rfl⟩
    · exact hOut.2 i D ki (ForcingConditionGraphs.function_input hD hOldD) hOldD hOldK
    · have hSelf := ForcingConditionGraphs.function_input hD hOldD
      exact False.elim (hJ.wellOrder.linear.irrefl i hSelf hSelf)
  · rcases (hOG i ki).mp hki with hOldK | ⟨_,rfl⟩
    · have hSelf := ForcingConditionGraphs.function_input hOut.1 hOldK
      exact False.elim (hJ.wellOrder.linear.irrefl i hSelf hSelf)
    · exact hId.1


project_model selfExtension {m} (J next Domains Out W identity NewDomains NewOut) ↔ SelfExtension
  atom_rules [
    FunctionOn ↦ (ProjectSyntax.encode id (Source.SetLanguage.functionOn coord[0] coord[1])),
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[2]))]
  using [object_iff, source_encoding, source_edge, extensional_eq,
    project_source_rule ForcingConditionGraphs.functionOn, project_source_rule ForcingSupportSize.mapsTo,
    project_source_rule ForcingConditionGraphs.identityGraph, ConstructionDirectedWeightData.weightFamily]

end PPAC.Migration.ConstructionTowerSuccessor
