/- Pinned LocalRecords.System.Available/available_one/available_lower/
available_join/availability:549-598, consumed by AvailableRecords.classAvailability.
Availability is the literal preimage of the SAME internal restriction family.
Reuse native Separation, existing Sub algebra, range intersections and ConeIdeal. -/
import PPAC.Migration.ForcingEligibleSystem
import PPAC.Migration.ConstructionComponentVertices

namespace PPAC.Migration.ForcingSystemAvailability
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (MapsTo Injection)
open ForcingDiagramOrder (Sub Le)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionBaseMonoid (Divides)
open ConstructionProbeCones (JoinProperty)
open ConstructionIdealProbes (ConeIdeal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Available (D mul objects maps r x n : M.Carrier .set) : Prop :=
  ∃ s Os z f y, Sub D mul r n s ∧ PureKuratowski.PairMember M s Os objects ∧
    PureKuratowski.Code M z s r ∧ PureKuratowski.PairMember M z f maps ∧
    (Project.FirstOrderSemantics.reduct M).mem y Os ∧ PureKuratowski.PairMember M y x f

theorem exists_map (hM : FirstOrder.Theory.Models M nativeZF)
    {D mul diagrams objImage objects S mapImage maps r s Or Os : M.Carrier .set}
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects) (hs : PureKuratowski.PairMember M s Os objects)
    (hrs : Le D mul r s) :
    ∃ z f, PureKuratowski.Code M z s r ∧ PureKuratowski.PairMember M z f maps ∧ MapsTo Os Or f := by
  obtain ⟨z,hz⟩ := KuratowskiZF.exists_code hM s r
  have hzS := (hS z).mpr ⟨s,r,ForcingConditionGraphs.function_input hObj.1 hs,
    ForcingConditionGraphs.function_input hObj.1 hr,hrs,hz⟩
  obtain ⟨f,hf,_⟩ := hMaps.1.2 z hzS
  exact ⟨z,f,hz,hf,hSys.1 s r Os Or z f hs hr hz hf⟩

/-- Source sub_mono, using existing sub construction, sub_sub and sub_eq. -/
theorem sub_mono (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e r s t n m : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hs : Injection D I s) (ht : Injection D I t)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n D)
    (hnm : Divides D mul n m) (hS : Sub D mul r n s) (hT : Sub D mul r m t) :
    Le D mul s t := by
  obtain ⟨b,hb,hprod⟩ := hnm
  obtain ⟨t',ht',hSub⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 b hb) hs
  have he := ConstructionComponentVertices.sub_eq hM ht' ht
    (ForcingDiagramPoset.sub_sub hm hn hb hprod hS hSub) hT
  exact ⟨b,hb,he ▸ hSub⟩

theorem available_one (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r Or x : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hrI : Injection D I r)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x Or) :
    Available D mul objects maps r x e := by
  obtain ⟨z,f,hz,hf,_⟩ := exists_map hM hObj hS hMaps hSys hr hr (ForcingDiagramPoset.le_refl hm hrI)
  exact ⟨r,Or,z,f,x,ForcingDiagramPoset.sub_one hm hrI,hr,hz,hf,hx,
    (hSys.2.1 r Or z f hr hz hf x x).mpr ⟨hx,rfl⟩⟩

theorem available_lower (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r Or x n m : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n D)
    (hnm : Divides D mul n m) (hAvailable : Available D mul objects maps r x m) :
    Available D mul objects maps r x n := by
  have hrI := (hDiagrams r).mp (ForcingConditionGraphs.function_input hObj.1 hr)
  obtain ⟨sm,Om,zm,fm,ym,hSubm,hOm,hzm,hfm,hym,heym⟩ := hAvailable
  have hsmI := (hDiagrams sm).mp (ForcingConditionGraphs.function_input hObj.1 hOm)
  obtain ⟨sn,hsnI,hSubn⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 n hn) hrI
  obtain ⟨On,hOn,_⟩ := hObj.1.2 sn ((hDiagrams sn).mpr hsnI)
  have hnmLe := sub_mono hM hm hsnI hsmI hn hnm hSubn hSubm
  obtain ⟨zmn,fmn,hzmn,hfmn,hMN⟩ := exists_map hM hObj hS hMaps hSys hOn hOm hnmLe
  obtain ⟨zn,fn,hzn,hfn,_⟩ := exists_map hM hObj hS hMaps hSys hr hOn ⟨n,hn,hSubn⟩
  have hcomp := hSys.2.2.1 sm sn r Om On Or zmn zn zm fmn fn fm hOm hOn hr hzmn hzn hzm hfmn hfn hfm
  obtain ⟨_,yn,heMN,heNR⟩ := (hcomp ym x).mp heym
  exact ⟨sn,On,zn,fn,yn,hSubn,hOn,hzn,hfn,hMN.2 ym yn heMN,heNR⟩

theorem available_join (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r Or x n m k : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n D)
    (hmD : (Project.FirstOrderSemantics.reduct M).mem m D)
    (hk : (Project.FirstOrderSemantics.reduct M).mem k D) (hJoin : JoinProperty D mul n m k)
    (hnAvail : Available D mul objects maps r x n) (hmAvail : Available D mul objects maps r x m) :
    Available D mul objects maps r x k := by
  have hrI := (hDiagrams r).mp (ForcingConditionGraphs.function_input hObj.1 hr)
  obtain ⟨sn,On,zn,fn,yn,hSubn,hOn,hzn,hfn,hyn,heyn⟩ := hnAvail
  obtain ⟨sm,Om,zm,fm,ym,hSubm,hOm,hzm,hfm,hym,heym⟩ := hmAvail
  have hsnI := (hDiagrams sn).mp (ForcingConditionGraphs.function_input hObj.1 hOn)
  have hsmI := (hDiagrams sm).mp (ForcingConditionGraphs.function_input hObj.1 hOm)
  obtain ⟨sk,hskI,hSubk⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 k hk) hrI
  obtain ⟨Ok,hOk,_⟩ := hObj.1.2 sk ((hDiagrams sk).mpr hskI)
  have hkk : Divides D mul k k := ⟨e,hm.1.1,(hm.1.2 k hk k).2.mpr rfl⟩
  obtain ⟨hnk,hmk⟩ := (hJoin k hk).mpr hkk
  have hnkLe := sub_mono hM hm hsnI hskI hn hnk hSubn hSubk
  have hmkLe := sub_mono hM hm hsmI hskI hmD hmk hSubm hSubk
  obtain ⟨zkn,fkn,hzkn,hfkn,_⟩ := exists_map hM hObj hS hMaps hSys hOn hOk hnkLe
  obtain ⟨zkm,fkm,hzkm,hfkm,_⟩ := exists_map hM hObj hS hMaps hSys hOm hOk hmkLe
  obtain ⟨zk,fk,hzk,hfk,_⟩ := exists_map hM hObj hS hMaps hSys hr hOk ⟨k,hk,hSubk⟩
  have hInter := ConstructionDiagramPlacements.range_inter_sub hrI hSubn hSubm hSubk hJoin
  obtain ⟨yk,hyk,hekn,_⟩ := hSys.2.2.2.2 sk sn sm r Ok On Om Or zn zm zkn zkm fn fm fkn fkm yn ym x
    hOk hOn hOm hr hzn hzm hzkn hzkm hfn hfm hfkn hfkm hInter heyn heym
  have hcomp := hSys.2.2.1 sk sn r Ok On Or zkn zn zk fkn fn fk hOk hOn hr hzkn hzn hzk hfkn hfn hfk
  exact ⟨sk,Ok,zk,fk,yk,hSubk,hOk,hzk,hfk,hyk,(hcomp yk x).mpr ⟨hyk,yn,hekn,heyn⟩⟩

def Carrier (D mul objects maps r x a U : M.Carrier .set) : Prop :=
  ∀ n, (Project.FirstOrderSemantics.reduct M).mem n U ↔
    (Project.FirstOrderSemantics.reduct M).mem n D ∧ Divides D mul n a ∧ Available D mul objects maps r x n

theorem carrier_ideal (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r Or x a U : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x Or)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a D)
    (hU : Carrier D mul objects maps r x a U) : ConeIdeal D mul a U := by
  have hrI := (hDiagrams r).mp (ForcingConditionGraphs.function_input hObj.1 hr)
  refine ⟨fun n hn => ((hU n).mp hn).1,ha,?_,?_,?_,?_⟩
  · exact ⟨e,(hU e).mpr ⟨hm.1.1,⟨a,ha,(hm.1.2 a ha a).1.mpr rfl⟩,
      available_one hM hm hrI hObj hS hMaps hSys hr hx⟩⟩
  · exact fun n hn => ((hU n).mp hn).2.1
  · intro n m hn hmU hnm
    obtain ⟨_,hma,hmAvail⟩ := (hU m).mp hmU
    exact (hU n).mpr ⟨hn,ConstructionProbeGates.divides_trans hm hn hnm hma,
      available_lower hM hm hDiagrams hObj hS hMaps hSys hr hn hnm hmAvail⟩
  · intro n m k hnU hmU hk hJoin
    obtain ⟨hn,hna,hnAvail⟩ := (hU n).mp hnU
    obtain ⟨hmD,hma,hmAvail⟩ := (hU m).mp hmU
    exact (hU k).mpr ⟨hk,(hJoin a ha).mp ⟨hna,hma⟩,
      available_join hM hm hDiagrams hObj hS hMaps hSys hr hn hmD hk hJoin hnAvail hmAvail⟩

def available {m : Nat} (D mul objects maps r x n : Fin m) : Formula m :=
  let up : Fin m → Fin (m+5) := fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc
  let s := (Fin.last m).castSucc.castSucc.castSucc.castSucc
  let Os := (Fin.last (m+1)).castSucc.castSucc.castSucc
  let z := (Fin.last (m+2)).castSucc.castSucc
  let f := (Fin.last (m+3)).castSucc
  let y := (Fin.last (m+4))
  .ex (.ex (.ex (.ex (.ex (((ForcingDiagramOrder.sub (up D) (up mul) (up r) (up n) s).conj ((Source.SetLanguage.edge (up objects) s Os).conj ((PairSyntax.ordered z s (up r)).conj ((Source.SetLanguage.edge (up maps) z f).conj ((Formula.mem y Os).conj (Source.SetLanguage.edge f y (up x))))))))))))

theorem available_semantics {m : Nat} (env : Fin m → M.Carrier .set) (D mul objects maps r x n : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (available D mul objects maps r x n) ↔
      Available (env D) (env mul) (env objects) (env maps) (env r) (env x) (env n) := by
  simp only [available,Available,Formula.Realize,ForcingDiagramOrder.sub_semantics (M := M),
    KuratowskiZF.source_edge,KuratowskiZF.source_code,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def carrier {m : Nat} (D mul objects maps r x a U : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) U.castSucc).iff ((Formula.mem (Fin.last m) D.castSucc).conj
    ((ConstructionBaseMonoid.divides D.castSucc mul.castSucc (Fin.last m) a.castSucc).conj
      (available D.castSucc mul.castSucc objects.castSucc maps.castSucc r.castSucc x.castSucc (Fin.last m)))))

theorem carrier_semantics {m : Nat} (env : Fin m → M.Carrier .set) (D mul objects maps r x a U : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (carrier D mul objects maps r x a U) ↔
      Carrier (env D) (env mul) (env objects) (env maps) (env r) (env x) (env a) (env U) := by
  simp only [carrier,Carrier,Source.Formula.iff,Formula.Realize,ConstructionBaseMonoid.divides_semantics (M := M),
    available_semantics (M := M),Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h n => ⟨(h n).1,(h n).2⟩,fun h n => ⟨(h n).mp,(h n).mpr⟩⟩

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF)
    (D mul objects maps r x a : M.Carrier .set) : ∃ U, Carrier D mul objects maps r x a U := by
  let schema : Project.UnarySchema 7 := {
    body := ProjectSyntax.encode id ((ConstructionBaseMonoid.divides (1 : Fin 8) 2 0 7).conj
      (available 1 2 3 4 5 6 0))
    freeClosed := ProjectSyntax.freeClosed _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases D (Fin.cases mul (Fin.cases objects (Fin.cases maps (Fin.cases r (Fin.cases x (fun _ => a)))))),
    free := fun _ => D }
  obtain ⟨U,hU⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env D
  refine ⟨U,fun n => ?_⟩
  simpa only [schema,env,Project.UnarySchema.denote,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    Formula.Realize,ConstructionBaseMonoid.divides_semantics (M := M),available_semantics (M := M)] using! hU n

def AllIdeals (D mul objects maps : M.Carrier .set) : Prop :=
  ∀ r Or a x, PureKuratowski.PairMember M r Or objects →
    (Project.FirstOrderSemantics.reduct M).mem x Or →
    (Project.FirstOrderSemantics.reduct M).mem a D →
    ∃ U, Carrier D mul objects maps r x a U ∧ ConeIdeal D mul a U

theorem all_ideals (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps) :
    AllIdeals D mul objects maps := by
  intro r Or a x hr hx ha
  obtain ⟨U,hU⟩ := exists_carrier hM D mul objects maps r x a
  exact ⟨U,hU,carrier_ideal hM hm hDiagrams hObj hS hMaps hSys hr hx ha hU⟩


end PPAC.Migration.ForcingSystemAvailability
