/- Pinned MonoidRounds Under M limits/fromBase_naturality and
DirectedColimit.profile. Consume the ALREADY COMPLETE weighted colimit;
construct its actual fromBase map and ALL commuting triangles. No new
colimit/choice/recursion backend or restricted rank/model is introduced. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionDirectedColimit
import PPAC.Migration.ConstructionTowerSuccessor

namespace PPAC.Migration.ConstructionTowerLimit
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingConditionGraphs (FunctionOn function_unique)
open ForcingDiagramOrder (Product)
open ConstructionProbeMappedPath (NodeMap)
open ConstructionRoundFields
open ConstructionDirectedSystem
open ConstructionDirectedMonoidData (Family HomLaws ConicalFamily)
open ConstructionDirectedConservativeData (ConservativeTransitions JoinsFamily)
open ConstructionDirectedWeightData (WeightFamily Stable HeightBounds CostBounds UniformFamily SupremumLaws)
open ConstructionRealCuts (CutCarrier Cut)
open ConstructionTowerSuccessor (FullLegs ProfileLegs BaseNatural)
set_option maxRecDepth 8192

def OriginLegs (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C : M.Carrier .set) : Prop :=
  FunctionOn J Origins ∧ ∀ i N mulN eN markN HN CN fi,
    (Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i N Domains → PureKuratowski.PairMember M i mulN Muls →
    PureKuratowski.PairMember M i eN Units → PureKuratowski.PairMember M i markN Marks →
    PureKuratowski.PairMember M i HN Heights → PureKuratowski.PairMember M i CN Costs →
    PureKuratowski.PairMember M i fi Origins →
    MapFields hM w Q D N mul mulN e eN mark markN H C HN CN fi

def OriginProfiles (w J Domains Muls Origins D mul : M.Carrier .set) : Prop :=
  ∀ i N mulN fi, (Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i N Domains → PureKuratowski.PairMember M i mulN Muls →
    PureKuratowski.PairMember M i fi Origins → Profiles w D N mul mulN fi

def OriginNatural (J E F Origins : M.Carrier .set) : Prop :=
  ∀ i j fi fj t, (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J → PureKuratowski.PairMember M i j E →
    PureKuratowski.PairMember M i fi Origins → PureKuratowski.PairMember M j fj Origins →
    Product F i j t → NodeMap fi t fj

def ProfileTransitions (w J E Domains F Muls : M.Carrier .set) : Prop :=
  ∀ i j D N mul mulN t, (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J → PureKuratowski.PairMember M i j E →
    PureKuratowski.PairMember M i D Domains → PureKuratowski.PairMember M j N Domains →
    PureKuratowski.PairMember M i mul Muls → PureKuratowski.PairMember M j mulN Muls →
    Product F i j t → Profiles w D N mul mulN t

/-- Typed transition persistence discharges the ACTUAL source hP.
The MapsTo guard on supplied mapped graphs is essential here. -/
theorem persistent_of_transitions (hM : FirstOrder.Theory.Models M nativeZF)
    {w J E Domains F Muls i D mul a b d p node : M.Carrier .set}
    (hCons : ConservativeTransitions J E Domains F Muls)
    (hProfiles : ProfileTransitions w J E Domains F Muls)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (hD : PureKuratowski.PairMember M i D Domains) (hm : PureKuratowski.PairMember M i mul Muls)
    (hp : ConstructionPersistentProfiles.ProbeProfile w D mul a b d p node) :
    ConstructionDirectedProfiles.PersistentProfile J E Domains F Muls w i a b d p node := by
  intro j N mulN t mapped aa bb dd pp hj hij hN hmulN ht hMapped hNode ha hb hd hpp
  have hCv := hCons i j D N mul mulN t hi hj hij hD hN hm hmulN ht
  obtain ⟨mapped',aa',bb',dd',pp',hNode',ha',hb',hd',hpp',hProfile⟩ :=
    hProfiles i j D N mul mulN t hi hj hij hD hN hm hmulN ht a b d p node hp
  have heNode := ConstructionRequestMaps.node_map_unique hM hProfile.2.2.2.2.1 hMapped hNode' hNode
  have hea := function_unique hCv.1.1.1 ha' ha
  have heb := function_unique hCv.1.1.1 hb' hb
  have hed := function_unique hCv.1.1.1 hd' hd
  have hep := function_unique hCv.1.1.1 hpp' hpp
  simpa only [heNode,hea,heb,hed,hep] using hProfile

theorem origin_at (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C i : M.Carrier .set}
    (hFam : Family J Domains Muls Units) (hMarks : FunctionOn J Marks)
    (hH : FunctionOn J Heights) (hC : FunctionOn J Costs)
    (hOrigins : OriginLegs hM w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J) :
    ∃ N mulN eN markN HN CN fi, PureKuratowski.PairMember M i N Domains ∧
      PureKuratowski.PairMember M i mulN Muls ∧ PureKuratowski.PairMember M i eN Units ∧
      PureKuratowski.PairMember M i markN Marks ∧ PureKuratowski.PairMember M i HN Heights ∧
      PureKuratowski.PairMember M i CN Costs ∧ PureKuratowski.PairMember M i fi Origins ∧
      ForcingDiagramPoset.LeftCancelMonoid N mulN eN ∧
      MapFields hM w Q D N mul mulN e eN mark markN H C HN CN fi := by
  obtain ⟨N,mulN,eN,hN,hm,he,hMon⟩ := ConstructionDirectedMonoidData.family_at hFam hi
  obtain ⟨markN,ha,_⟩ := hMarks.2 i hi
  obtain ⟨HN,hh,_⟩ := hH.2 i hi
  obtain ⟨CN,hc,_⟩ := hC.2 i hi
  obtain ⟨fi,hfi,_⟩ := hOrigins.1.2 i hi
  exact ⟨N,mulN,eN,markN,HN,CN,fi,hN,hm,he,ha,hh,hc,hfi,hMon,
    hOrigins.2 i N mulN eN markN HN CN fi hi hN hm he ha hh hc hfi⟩

theorem full_legs (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top J E Domains F Muls Units Marks Heights Costs L projection G unit mark HL LC K : M.Carrier .set}
    (hFam : Family J Domains Muls Units) (hMarks : FunctionOn J Marks)
    (hWH : FunctionOn J Heights) (hWC : FunctionOn J Costs)
    (hK : ConstructionDirectedCocone.Cocone J E Domains F L projection K)
    (hLegs : ConstructionDirectedLift.Legs J Domains Muls Units K L G unit)
    (hMarkLegs : ConstructionDirectedLift.MarkLegs J Marks K mark)
    (hWeights : ConstructionDirectedHeightCost.Laws hM w Q R top J Domains Muls Heights Costs L projection G HL LC) :
    FullLegs hM w Q J Domains Muls Units Marks Heights Costs K L G unit mark HL LC := by
  obtain ⟨_,_,_,_,_,_,_,_,hOld⟩ := hWeights
  refine ⟨hFam.1,hFam.2.1,hFam.2.2.1,hMarks,hWH,hWC,?_⟩
  intro i D mul e a H C ki hi hD hm he ha hH hC hki
  have hBasic := hLegs i D mul e ki hi hD hm he hki
  have hW := hOld i D mul H C ki hi hD hm hH hC (hK.1.2 i D ki hi hD hki)
    (hK.2.2 i D ki hi hD hki)
  exact ⟨hBasic.2.2,hBasic.1,hBasic.2.1,hMarkLegs i a ki hi ha hki,hW⟩

theorem profile_legs (hM : FirstOrder.Theory.Models M nativeZF)
    {w J E Domains F Muls Units C L projection B G unit K : M.Carrier .set}
    (hFam : Family J Domains Muls Units) (hE : IndexLaws J E) (hT : TransitionLaws J E Domains F)
    (hCons : ConservativeTransitions J E Domains F Muls)
    (hC : ConstructionDirectedLimitCarrier.Representatives J Domains C) (hp : MapsTo C L projection)
    (hL : ConstructionDirectedLimitCarrier.Carrier J E Domains F C L)
    (hP : ConstructionDirectedLimitCarrier.Projection J E Domains F C projection)
    (hEq : ConstructionDirectedLimitCarrier.EqualityLaw J E Domains F projection) (hG : MapsTo B L G)
    (hGraph : ConstructionDirectedProduct.Graph J Domains Muls projection G)
    (hMon : ForcingDiagramPoset.LeftCancelMonoid L G unit)
    (hImage : ConstructionDirectedMonoid.UnitImage J Domains Units projection unit)
    (hK : ConstructionDirectedCocone.Cocone J E Domains F L projection K)
    (hProfiles : ProfileTransitions w J E Domains F Muls) :
    ProfileLegs w J Domains Muls K L G := by
  intro i D mul ki hi hD hm hki a b d p node hProfile
  obtain ⟨e,he,_⟩ := hFam.2.2.1.2 i hi
  have hTransport := ConstructionDirectedProfiles.profile_transport hM hFam hE hT hCons
    hC hp hL hP hEq hG hGraph hMon hImage hi hD hm he
    (hK.1.2 i D ki hi hD hki) (hK.2.2 i D ki hi hD hki)
  exact hTransport w a b d p node hProfile.1 hProfile.2.1 hProfile.2.2.1 hProfile.2.2.2.1
    hProfile.2.2.2.2.1 (persistent_of_transitions hM hCons hProfiles hi hD hm hProfile)

/-- Directedness and existing naturality make every old-stage image of a
base element have the SAME limit value. No choice of a stage per element. -/
theorem origin_images_eq (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q J E Domains F Muls Units Marks Heights Costs Origins D mul e mark H C
      K L i j fi fj ki kj x xi xj zi zj : M.Carrier .set}
    (hFam : Family J Domains Muls Units) (hE : IndexLaws J E) (hT : TransitionLaws J E Domains F)
    (hCons : ConservativeTransitions J E Domains F Muls)
    (hMarks : FunctionOn J Marks) (hWH : FunctionOn J Heights) (hWC : FunctionOn J Costs)
    (hOrigins : OriginLegs hM w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C)
    (hNat : OriginNatural J E F Origins) (hK : WeightFamily J Domains L K)
    (hStable : Stable J E Domains F K)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hfi : PureKuratowski.PairMember M i fi Origins) (hfj : PureKuratowski.PairMember M j fj Origins)
    (hki : PureKuratowski.PairMember M i ki K) (hkj : PureKuratowski.PairMember M j kj K)
    (hxi : PureKuratowski.PairMember M x xi fi) (hxj : PureKuratowski.PairMember M x xj fj)
    (hzi : PureKuratowski.PairMember M xi zi ki) (hzj : PureKuratowski.PairMember M xj zj kj) : zi = zj := by
  obtain ⟨Di,mi,ei,ai,Hi,Ci,fi',hDi,hmi,hei,hai,hHi,hCi,hfi',hMonI,hMapI⟩ :=
    origin_at hM hFam hMarks hWH hWC hOrigins hi
  obtain ⟨Dj,mj,ej,aj,Hj,Cj,fj',hDj,hmj,hej,haj,hHj,hCj,hfj',hMonJ,hMapJ⟩ :=
    origin_at hM hFam hMarks hWH hWC hOrigins hj
  have hfiEq := function_unique hOrigins.1 hfi' hfi
  have hfjEq := function_unique hOrigins.1 hfj' hfj
  subst fi'; subst fj'
  obtain ⟨k,hk,hik,hjk⟩ := hE.2.2 i j hi hj
  obtain ⟨Dk,mk,ek,ak,Hk,Ck,fk,hDk,hmk,hek,hak,hHk,hCk,hfk,_,hMapK⟩ :=
    origin_at hM hFam hMarks hWH hWC hOrigins hk
  obtain ⟨kk,hkk,_⟩ := hK.1.2 k hk
  obtain ⟨_,hti⟩ := hT.1 i k ei ⟨hi,Di,hDi,hMonI.1.1⟩ hk hik
  obtain ⟨ti,hFti,_⟩ := hti.2.2
  obtain ⟨_,htj⟩ := hT.1 j k ej ⟨hj,Dj,hDj,hMonJ.1.1⟩ hk hjk
  obtain ⟨tj,hFtj,_⟩ := htj.2.2
  have hTi := (hCons i k Di Dk mi mk ti hi hk hik hDi hDk hmi hmk hFti).1.1
  have hTj := (hCons j k Dj Dk mj mk tj hj hk hjk hDj hDk hmj hmk hFtj).1.1
  have hxiD := hMapI.1.1.1.2 x xi hxi
  have hxjD := hMapJ.1.1.1.2 x xj hxj
  obtain ⟨yi,hyi,_⟩ := hTi.1.2 xi hxiD
  obtain ⟨yj,hyj,_⟩ := hTj.1.2 xj hxjD
  have hFki := ((hNat i k fi fk ti hi hk hik hfi hfk hFti) x yi).mpr ⟨xi,hxi,hyi⟩
  have hFkj := ((hNat j k fj fk tj hj hk hjk hfj hfk hFtj) x yj).mpr ⟨xj,hxj,hyj⟩
  have hEqY := function_unique hMapK.1.1.1.1 hFki hFkj
  have hsi := hStable i k xi yi zi ki kk hik
    ⟨⟨hi,Di,hDi,hxiD⟩,⟨hk,Dk,hDk,hTi.2 xi yi hyi⟩,ti,hFti,hyi⟩ hki hkk hzi
  have hsj := hStable j k xj yj zj kj kk hjk
    ⟨⟨hj,Dj,hDj,hxjD⟩,⟨hk,Dk,hDk,hTj.2 xj yj hyj⟩,tj,hFtj,hyj⟩ hkj hkk hzj
  exact function_unique (hK.2 k Dk kk hk hDk hkk).1 hsi (hEqY.symm ▸ hsj)

theorem exists_base (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q J E Domains F Muls Units Marks Heights Costs Origins D mul e mark H C
      K L G unit markL HL LC : M.Carrier .set}
    (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i J)
    (hFam : Family J Domains Muls Units) (hE : IndexLaws J E) (hT : TransitionLaws J E Domains F)
    (hCons : ConservativeTransitions J E Domains F Muls)
    (hOrigins : OriginLegs hM w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C)
    (hNat : OriginNatural J E F Origins)
    (hK : WeightFamily J Domains L K) (hStable : Stable J E Domains F K)
    (hFull : FullLegs hM w Q J Domains Muls Units Marks Heights Costs K L G unit markL HL LC)
    (hMon : ForcingDiagramPoset.LeftCancelMonoid L G unit) :
    ∃ base, MapFields hM w Q D L mul G e unit mark markL H C HL LC base ∧
      BaseNatural J Origins K base ∧
      (OriginProfiles w J Domains Muls Origins D mul → ProfileLegs w J Domains Muls K L G →
        Profiles w D L mul G base) ∧
      ∀ other, MapsTo D L other → BaseNatural J Origins K other → other = base := by
  obtain ⟨i0,hi0⟩ := hne
  obtain ⟨N,mulN,eN,markN,HN,CN,f0,hN,hm,he,ha,hH,hC,hf0,hMonN,hMap0⟩ :=
    origin_at hM hFam hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2.1 hOrigins hi0
  obtain ⟨k0,hk0,_⟩ := hK.1.2 i0 hi0
  have hMapK := hFull.2.2.2.2.2.2 i0 N mulN eN markN HN CN k0 hi0 hN hm he ha hH hC hk0
  obtain ⟨base,hBase,hComp,hFields⟩ := exists_fromBase hM hMonN hMon hMap0 hMapK
  have hNatural : BaseNatural J Origins K base := by
    intro i fi ki hi hfi hki x z
    constructor
    · intro hxz
      obtain ⟨x0,hx0,hx0z⟩ := (hComp x z).mp hxz
      obtain ⟨Ni,mi,ei,ai,Hi,Ci,fi',hNi,hmi,hei,hai,hHi,hCi,hfi',_,hMi⟩ :=
        origin_at hM hFam hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2.1 hOrigins hi
      have hefi := function_unique hOrigins.1 hfi' hfi
      subst fi'
      obtain ⟨xi,hxi,_⟩ := hMi.1.1.1.1.2 x (ForcingConditionGraphs.function_input hBase.1 hxz)
      obtain ⟨zi,hzi,_⟩ := (hK.2 i Ni ki hi hNi hki).1.2 xi (hMi.1.1.1.2 x xi hxi)
      have heq := origin_images_eq hM hFam hE hT hCons hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2.1
        hOrigins hNat hK hStable hi0 hi hf0 hfi hk0 hki hx0 hxi hx0z hzi
      exact ⟨xi,hxi,heq.symm ▸ hzi⟩
    · rintro ⟨xi,hxi,hxiz⟩
      obtain ⟨Ni,mi,ei,ai,Hi,Ci,fi',hNi,hmi,hei,hai,hHi,hCi,hfi',_,hMi⟩ :=
        origin_at hM hFam hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2.1 hOrigins hi
      have hefi := function_unique hOrigins.1 hfi' hfi
      subst fi'
      obtain ⟨x0,hx0,_⟩ := hMap0.1.1.1.1.2 x (ForcingConditionGraphs.function_input hMi.1.1.1.1 hxi)
      obtain ⟨z0,hz0,_⟩ := (hK.2 i0 N k0 hi0 hN hk0).1.2 x0 (hMap0.1.1.1.2 x x0 hx0)
      have heq := origin_images_eq hM hFam hE hT hCons hFull.2.2.2.1 hFull.2.2.2.2.1 hFull.2.2.2.2.2.1
        hOrigins hNat hK hStable hi0 hi hf0 hfi hk0 hki hx0 hxi hz0 hxiz
      exact heq ▸ (hComp x z0).mpr ⟨x0,hx0,hz0⟩
  refine ⟨base,hFields,hNatural,?_,?_⟩
  · intro hOP hKP
    exact profiles_comp hComp (hOP i0 N mulN f0 hi0 hN hm hf0) (hKP i0 N mulN k0 hi0 hN hm hk0)
  · intro other hOther hNatOther
    exact SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
      ((ForcingSupportSize.native_mapsTo hM D L other).mp hOther).1.1
      ((ForcingSupportSize.native_mapsTo hM D L base).mp hBase).1.1
      (fun x z => (hNatOther i0 f0 k0 hi0 hf0 hk0 x z).trans (hComp x z).symm)


/-- Actual complete UNDER-base limit. The canonical quotient/projection and
weighted universal colimit are retained alongside every new tower field. -/
def Result (hM : FirstOrder.Theory.Models M nativeZF)
    (J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C
      L G unit markL HL LC K base : M.Carrier .set) : Prop :=
  ∃ rep projection B, ConstructionDirectedLimitCarrier.Representatives J Domains rep ∧
    MapsTo rep L projection ∧ ConstructionDirectedLimitCarrier.Carrier J E Domains F rep L ∧
    ConstructionDirectedLimitCarrier.Projection J E Domains F rep projection ∧
    ConstructionProbeLetters.Representatives L L B ∧ MapsTo B L G ∧
    ConstructionDirectedProduct.Graph J Domains Muls projection G ∧
    ConstructionDirectedMonoid.UnitImage J Domains Units projection unit ∧
    ConstructionDirectedMarks.MarkImage J Marks projection markL ∧
    ConstructionDirectedHeightCost.Laws hM w Q R top J Domains Muls Heights Costs L projection G HL LC ∧
    ObjectFields hM w Q R top L G unit markL HL LC ∧
    ConstructionDirectedCocone.Cocone J E Domains F L projection K ∧
    FullLegs hM w Q J Domains Muls Units Marks Heights Costs K L G unit markL HL LC ∧
    ProfileLegs w J Domains Muls K L G ∧
    MapFields hM w Q D L mul G e unit mark markL H C HL LC base ∧
    BaseNatural J Origins K base ∧ Profiles w D L mul G base ∧
    ConstructionDirectedColimit.Colimit J E Domains F Muls Units Heights Costs Marks L projection G unit markL HL LC ∧
    ConstructionDirectedCardinality.Bound hM J Domains L ∧
    ∀ other, MapsTo D L other → BaseNatural J Origins K other → other = base
model_theorem exists_system (hM : FirstOrder.Theory.Models M nativeZF)
    (J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C : M.Carrier .set)
    ⟪directedLimitData⟫
    (hCon : ConicalFamily J Domains Muls Units) (hJoins : JoinsFamily J Domains Muls Units)
    (hMarks : ConstructionDirectedMarks.MarkFamily J Domains Units Marks)
    (hMarkStable : ConstructionDirectedMarks.Stable J E Domains F Marks)
    (hProfiles : ProfileTransitions w J E Domains F Muls)
    (hOrigins : OriginLegs hM w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C)
    (hNat : OriginNatural J E F Origins) (hOP : OriginProfiles w J Domains Muls Origins D mul) :

    ∃ L G unit markL HL LC K base,
      Result hM J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C
        L G unit markL HL LC K base := by
  obtain ⟨rep,L,projection,B,G,unit,markL,hRep,hp,hL,hP,hEq,hB,hG,hGraph,hu,hImage,hMon,hConL,hJoinsL,
      hmark,hneMark,hMarkImage,_,HL,LC,hWeights,hCard,K,hKC,hLegs,hMarkLegs,hWeighted,hUniversal⟩ :=
    ConstructionDirectedColimit.exists_system hM J E Domains F Muls Units w Q R top Heights Costs Marks
      hne hE hT hFam hHom hCons hw hQ hR hTop hWH hWC hStableH hStableC hHB hCB hUniform hSup hCon hJoins hMarks hMarkStable
  have hFull := full_legs hM hFam hMarks.1 hWH.1 hWC.1 hKC hLegs hMarkLegs hWeights
  have hProfilesL := profile_legs hM hFam hE hT hCons hRep hp hL hP hEq hG hGraph hMon hImage hKC hProfiles
  obtain ⟨base,hBase,hNatural,hBaseProfiles,hUnique⟩ := exists_base hM hne hFam hE hT hCons
    hOrigins hNat hKC.1 hKC.2.1 hFull hMon
  have hObject : ObjectFields hM w Q R top L G unit markL HL LC := by
    have hwts := hWeights
    obtain ⟨hHL,_,hLC,_,hHeight,hCost,hUniformL,hExact,_⟩ := hwts
    exact ⟨hMon,hConL,hJoinsL,hmark,hneMark,hHL,hHeight,hLC,hCost,hUniformL,hExact,B,hB,hG⟩
  exact ⟨L,G,unit,markL,HL,LC,K,base,rep,projection,B,hRep,hp,hL,hP,hB,hG,hGraph,hImage,hMarkImage,
    hWeights,hObject,hKC,hFull,hProfilesL,hBase,hNatural,hBaseProfiles hOP hProfilesL,
    ⟨K,hKC,hLegs,hMarkLegs,hWeighted,hUniversal⟩,hCard,hUnique⟩


def originLegs {m : Nat} (w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C : Fin m) : Project.Formula 1 m :=
  project_from OriginLegs {m} (w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C) atom_rules [
    FunctionOn ↦ (ProjectSyntax.encode id (Source.SetLanguage.functionOn coord[0] coord[1])),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields)]

theorem originLegs_freeClosed {m : Nat} (w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C : Fin m) :
    (originLegs w Q J Domains Muls Units Marks Heights Costs Origins D mul e mark H C).FreeClosed := by
  simp -implicitDefEqProofs [originLegs,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionRoundStepSyntax.mapFields_freeClosed]


def originProfiles {m : Nat} (w J Domains Muls Origins D mul : Fin m) : Project.Formula 1 m :=
  project_from OriginProfiles {m} (w J Domains Muls Origins D mul) atom_rules [Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]

theorem originProfiles_freeClosed {m : Nat} (w J Domains Muls Origins D mul : Fin m) :
    (originProfiles w J Domains Muls Origins D mul).FreeClosed := by
  simp -implicitDefEqProofs [originProfiles,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionRoundStepSyntax.profiles_freeClosed]


def originNatural {m : Nat} (J E F Origins : Fin m) : Project.Formula 1 m :=
  project_from OriginNatural {m} (J E F Origins) atom_rules [
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap)]

theorem originNatural_freeClosed {m : Nat} (J E F Origins : Fin m) :
    (originNatural J E F Origins).FreeClosed := by
  simp -implicitDefEqProofs [originNatural,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeMappedPathSyntax.nodeMap_freeClosed]


def profileTransitions {m : Nat} (w J E Domains F Muls : Fin m) : Project.Formula 1 m :=
  project_from ProfileTransitions {m} (w J E Domains F Muls) atom_rules [Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]

theorem profileTransitions_freeClosed {m : Nat} (w J E Domains F Muls : Fin m) :
    (profileTransitions w J E Domains F Muls).FreeClosed := by
  simp -implicitDefEqProofs [profileTransitions,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionRoundStepSyntax.profiles_freeClosed]


def result {m : Nat} (J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C L G unit markL HL LC K base : Fin m) : Project.Formula 1 m :=
  project_from Result {m} (J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C L G unit markL HL LC K base) atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    Projection ↦ (model_args% ConstructionDirectedLimitCarrier.projectionGraph),
    ObjectFields ↦ (model_args% ConstructionRoundStepSyntax.objectFields),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields),
    Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles),
    Bound ↦ (model_args% ConstructionDirectedCardinality.boundProperty)]

certify_project_model result {m} (J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C L G unit markL HL LC K base) ↔ Result hM
  using [source_encoding, ConstructionDirectedLimitCarrier.representatives,
    ConstructionDirectedLimitCarrier.carrier, ConstructionDirectedLimitCarrier.projectionGraph,
    ConstructionProbeLetters.representatives, ConstructionDirectedProduct.graph,
    ConstructionDirectedMonoid.unitImage, ConstructionDirectedMarks.markImage,
    ConstructionDirectedHeightCost.laws, ConstructionRoundStepSyntax.objectFields,
    ConstructionDirectedCocone.cocone, ConstructionTowerSuccessor.fullLegs,
    ConstructionTowerSuccessor.profileLegs, ConstructionRoundStepSyntax.mapFields,
    ConstructionTowerSuccessor.baseNatural, ConstructionRoundStepSyntax.profiles,
    ConstructionDirectedColimit.colimit, ConstructionDirectedCardinality.boundProperty,
    project_source_rule ForcingSupportSize.mapsTo, extensional_eq]

end PPAC.Migration.ConstructionTowerLimit
