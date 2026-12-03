/- Pinned Round.step/fromBase/map_succ as ONE deterministic stage packet.
Consume the SAME selected complete successor and existing all-old-leg update;
append its OWN actual identity leg. The common codec has six Object fields,
full incoming family, fromBase and the ACTUAL new internal index J. -/
import PPAC.Migration.ModelFormulaContract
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

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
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

theorem exists_value (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    {w Q R top zero one u D mul e mark H C N mulN eN markN HN CN f request
      J E Domains F Muls Units Marks Heights Costs K Origins next : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ p, ¬ (Project.FirstOrderSemantics.reduct M).mem p zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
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

def value {m : Nat} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next output : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
  (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionTowerSuccessor.extended
  w.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  R.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  top.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  e.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mark.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  H.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  C.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  N.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  mulN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  eN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  markN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  HN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  CN.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  f.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  request.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  J.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  E.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  F.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Muls.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Units.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Marks.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Heights.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Costs.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Origins.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (13 : Fin (m+14))) (.conj
  (ConstructionRoundSelection.pack (12 : Fin (m+14)) (11 : Fin (m+14)) (10 : Fin (m+14)) (9 : Fin (m+14)) (8
  : Fin (m+14)) (7 : Fin (m+14)) (6 : Fin (m+14)) (5 : Fin (m+14)) (4 : Fin (m+14)) (13 : Fin (m+14)))
  (.conj (ConstructionTowerSuccessor.graph
  J.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+14)) (12 : Fin (m+14))
  (3 : Fin (m+14))) (.conj (ConstructionDirectedWeightData.weightFamily
  J.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (12 : Fin (m+14)) (3 : Fin
  (m+14))) (.conj (ConstructionTowerSuccessor.selfExtension
  J.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  next.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (3 : Fin (m+14)) (12 : Fin
  (m+14)) (2 : Fin (m+14)) (1 : Fin (m+14)) (0 : Fin (m+14))) (ConstructionRoundSelection.pack (12 : Fin
  (m+14)) (11 : Fin (m+14)) (10 : Fin (m+14)) (9 : Fin (m+14)) (8 : Fin (m+14)) (7 : Fin (m+14)) (0 : Fin
  (m+14)) (5 : Fin (m+14)) J.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  output.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ))))))))))))))))))))

interpret_project_formula value {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request J E Domains F Muls Units Marks Heights Costs K Origins next output) ↔ Value hM
  closed_with [ConstructionTowerSuccessor.extended_freeClosed, ConstructionRoundSelection.pack_freeClosed,
    ConstructionTowerSuccessor.graph_freeClosed, ConstructionDirectedWeightData.weightFamily_freeClosed,
    ConstructionTowerSuccessor.selfExtension_freeClosed]
  interpreted_with [ConstructionTowerSuccessor.extended_semantics hM, ConstructionRoundSelection.pack_semantics hM,
    ConstructionTowerSuccessor.graph_semantics hM, ConstructionDirectedWeightData.weightFamily_semantics hM,
    ConstructionTowerSuccessor.selfExtension_semantics hM]

end PPAC.Migration.ConstructionTowerCanonicalSuccessor
