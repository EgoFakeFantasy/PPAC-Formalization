/- Pinned Round.step/fromBase/map_succ as ONE deterministic stage packet.
Consume the SAME selected complete successor and existing all-old-leg update;
append its OWN actual identity leg. The common codec has six Object fields,
full incoming family, fromBase and the ACTUAL new internal index J. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionTowerInitial

namespace PPAC.Migration.ConstructionTowerCanonicalSuccessor
ppac_model M in_universe u
open ConstructionRoundFields
open ConstructionDirectedWeightData (WeightFamily Stable)
open ConstructionTowerSuccessor (FullLegs ProfileLegs BaseNatural Extended)
set_option maxRecDepth 8192

def Value (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins next output : M.Carrier .set) : Prop :=
  ∃ raw W G unitW markW HL LC O baseW roots Out identity NewDomains NewOut,
    Extended hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins raw ∧
    ConstructionRoundSelection.Pack W G unitW markW HL LC O baseW roots raw ∧
    ConstructionTowerSuccessor.Graph J Domains K O W Out ∧ WeightFamily J Domains W Out ∧
    ConstructionTowerSuccessor.SelfExtension J next Domains Out W identity NewDomains NewOut ∧
    ConstructionRoundSelection.Pack W G unitW markW HL LC NewOut baseW J output

model_theorem value_unique ⟪constructibleOrderModel⟫
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins next x y : M.Carrier .set}
    (hx : Value hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next x)
    (hy : Value hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next y) : x = y := by
  obtain ⟨raw,W,G,unitW,markW,HL,LC,O,baseW,roots,Out,identity,NewDomains,NewOut,hExt,hRaw,hGraph,hOut,hSelf,hPack⟩ := hx
  obtain ⟨raw',W',G',unitW',markW',HL',LC',O',baseW',roots',Out',identity',NewDomains',NewOut',hExt',hRaw',hGraph',hOut',hSelf',hPack'⟩ := hy
  have heRaw := ConstructionRoundSelection.picked_unique hM hOrder hExt.1 hExt'.1
  subst raw'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ConstructionRoundSelection.pack_injective hRaw hRaw'
  have hCopy := hExt
  obtain ⟨_,W0,G0,unit0,mark0,H0,C0,O0,base0,roots0,Out0,hRaw0,_,_,_,_,_,_,_,_,_,_,hUnique,_⟩ := hCopy
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ConstructionRoundSelection.pack_injective hRaw0 hRaw
  have heOut := (hUnique Out hOut.1 hGraph).trans (hUnique Out' hOut'.1 hGraph').symm
  subst Out'
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionTowerCanonicalLimit.self_unique hM hSelf hSelf'
  exact ConstructionTowerCanonicalLimit.packet_unique hM hPack hPack'

model_theorem exists_value ⟪constructibleOrderModel⟫
    {w Q R top zero one u D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins next : M.Carrier .set}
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
    (hNatural : BaseNatural J Origins K f)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hNext : (Project.FirstOrderSemantics.reduct M).IsOrdinal next)
    (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf next J) :

    ∃ output, Value hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next output ∧
      ∀ other, Value hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next other → other = output := by
  obtain ⟨raw,hExt,_⟩ := ConstructionTowerSuccessor.exists_extended hM hOrder
    hw hz hzw hQ hR hu hone htop hObjD hObjN hf hq hK hStable hFull hProfiles hNatural
  have hCopy := hExt
  obtain ⟨_,W,G,unitW,markW,HL,LC,O,baseW,roots,Out,hRaw,_,_,hGraph,hOut,_,_,hFullW,_,_,_,_⟩ := hCopy
  obtain ⟨identity,NewDomains,NewOut,hSelf⟩ :=
    ConstructionTowerSuccessor.exists_self_extension hM hJ hNext hSucc hFullW.1 hOut
  obtain ⟨output,hPack⟩ := ConstructionRoundSelection.pack_exists hM W G unitW markW HL LC NewOut baseW J
  have hV : Value hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next output :=
    ⟨raw,W,G,unitW,markW,HL,LC,O,baseW,roots,Out,identity,NewDomains,NewOut,hExt,hRaw,hGraph,hOut,hSelf,hPack⟩
  exact ⟨output,hV,fun other hOther => value_unique hM hOrder hOther hV⟩

project_model value {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next output) ↔ Value hM
  atom_rules []
  using [ConstructionTowerSuccessor.extended, ConstructionRoundSelection.pack, ConstructionTowerSuccessor.graph,
    ConstructionDirectedWeightData.weightFamily, ConstructionTowerSuccessor.selfExtension]

end PPAC.Migration.ConstructionTowerCanonicalSuccessor
