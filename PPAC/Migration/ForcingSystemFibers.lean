/- Pinned AvailableRecords.restrict_range_iff/available_sub_iff/availability_sub/
Fiber/fiberRestrict_bijective:385-467. Actual restriction maps on exact fibers,
using existing System laws, availability, ideal contraction and reconstruction.
No independent chosen fiber bijection or assigned ideal is substituted. -/
import PPAC.Migration.ForcingSystemAvailability

namespace PPAC.Migration.ForcingSystemFibers
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (MapsTo Injection)
open ForcingDiagramOrder (Sub Product)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionIdealProbes (ConeIdeal)
open ConstructionIdealContraction (Contract)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ForcingSystemAvailability (Available Carrier)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem available_iff_at_sub (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul diagrams objImage objects S mapImage maps r s Os n z f x : M.Carrier .set}
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects) (hMaps : MapsTo S mapImage maps)
    (hs : PureKuratowski.PairMember M s Os objects) (hSub : Sub D mul r n s)
    (hz : PureKuratowski.Code M z s r) (hf : PureKuratowski.PairMember M z f maps) :
    Available D mul objects maps r x n ↔
      ∃ y, (Project.FirstOrderSemantics.reduct M).mem y Os ∧ PureKuratowski.PairMember M y x f := by
  constructor
  · rintro ⟨s',Os',z',f',y,hSub',hs',hz',hf',hy,hyx⟩
    have hsi := (hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)
    have hsi' := (hDiagrams s').mp (ForcingConditionGraphs.function_input hObj.1 hs')
    have es := ConstructionComponentVertices.sub_eq hM hsi hsi' hSub hSub'
    subst s'
    have eO := ForcingConditionGraphs.function_unique hObj.1 hs hs'
    subst Os'
    have ez := KuratowskiZF.code_unique hM hz hz'
    subst z'
    have ef := ForcingConditionGraphs.function_unique hMaps.1 hf hf'
    subst f'
    exact ⟨y,hy,hyx⟩
  · rintro ⟨y,hy,hyx⟩
    exact ⟨s,Os,z,f,y,hSub,hs,hz,hf,hy,hyx⟩

theorem available_sub_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r s Or Os n m nm z f y x : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects) (hs : PureKuratowski.PairMember M s Os objects)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n D)
    (hmD : (Project.FirstOrderSemantics.reduct M).mem m D) (hnm : Product mul n m nm)
    (hSub : Sub D mul r n s) (hz : PureKuratowski.Code M z s r)
    (hf : PureKuratowski.PairMember M z f maps) (hyx : PureKuratowski.PairMember M y x f) :
    Available D mul objects maps s y m ↔ Available D mul objects maps r x nm := by
  have hsI := (hDiagrams s).mp (ForcingConditionGraphs.function_input hObj.1 hs)
  obtain ⟨t,htI,hT⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 m hmD) hsI
  obtain ⟨Ot,hOt,_⟩ := hObj.1.2 t ((hDiagrams t).mpr htI)
  have hRT := ForcingDiagramPoset.sub_sub hm hn hmD hnm hSub hT
  have hnmD := ConstructionProbeTransitions.product_closed hm hn hmD hnm
  obtain ⟨zt,g,hzt,hg,_⟩ := ForcingSystemAvailability.exists_map hM hObj hS hMaps hSys hs hOt ⟨m,hmD,hT⟩
  obtain ⟨zr,h,hzr,hh,_⟩ := ForcingSystemAvailability.exists_map hM hObj hS hMaps hSys hr hOt ⟨nm,hnmD,hRT⟩
  rw [available_iff_at_sub hM hDiagrams hObj hMaps hOt hT hzt hg,
    available_iff_at_sub hM hDiagrams hObj hMaps hOt hRT hzr hh]
  have hcomp := hSys.2.2.1 t s r Ot Os Or zt z zr g f h hOt hs hr hzt hz hzr hg hf hh
  have hinj := (hSys.2.2.2.1 s r Os Or z f hs hr hz hf).2
  constructor
  · rintro ⟨v,hv,hvy⟩
    exact ⟨v,hv,(hcomp v x).mpr ⟨hv,y,hvy,hyx⟩⟩
  · rintro ⟨v,hv,hvx⟩
    obtain ⟨_,w,hvw,hwx⟩ := (hcomp v x).mp hvx
    exact ⟨v,hv,(hinj w y x hwx hyx) ▸ hvw⟩

theorem availability_sub (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r s Or Os a n c z f y x U V : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects) (hs : PureKuratowski.PairMember M s Os objects)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n D)
    (hc : (Project.FirstOrderSemantics.reduct M).mem c D) (hnc : Product mul n c a)
    (hSub : Sub D mul r n s) (hz : PureKuratowski.Code M z s r)
    (hf : PureKuratowski.PairMember M z f maps) (hyx : PureKuratowski.PairMember M y x f)
    (hU : Carrier D mul objects maps r x a U) (hV : Carrier D mul objects maps s y c V) :
    Contract D mul n U V := by
  intro m
  constructor
  · intro hmV
    obtain ⟨hmD,hmc,hmAvail⟩ := (hV m).mp hmV
    obtain ⟨nm,hnmD,hnm⟩ := (hm.2.1 n hn).1 m hmD
    exact ⟨hmD,nm,hnm,(hU nm).mpr ⟨hnmD,
      (ConstructionProbeConditionalJoins.left_mul_dvd_iff hm hn hmD hc hnm hnc).mpr hmc,
      (available_sub_iff hM hm hDiagrams hObj hS hMaps hSys hr hs hn hmD hnm hSub hz hf hyx).mp hmAvail⟩⟩
  · rintro ⟨hmD,nm,hnm,hnmU⟩
    obtain ⟨_,hnma,hnmAvail⟩ := (hU nm).mp hnmU
    exact (hV m).mpr ⟨hmD,
      (ConstructionProbeConditionalJoins.left_mul_dvd_iff hm hn hmD hc hnm hnc).mp hnma,
      (available_sub_iff hM hm hDiagrams hObj hS hMaps hSys hr hs hn hmD hnm hSub hz hf hyx).mpr hnmAvail⟩

def Fiber (D mul objects maps r Or a U X : M.Carrier .set) : Prop :=
  ∀ x, (Project.FirstOrderSemantics.reduct M).mem x X ↔
    (Project.FirstOrderSemantics.reduct M).mem x Or ∧ Carrier D mul objects maps r x a U

def fiber {m : Nat} (D mul objects maps r Or a U X : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) X.castSucc).iff ((Formula.mem (Fin.last m) Or.castSucc).conj
    (ForcingSystemAvailability.carrier D.castSucc mul.castSucc objects.castSucc maps.castSucc
      r.castSucc (Fin.last m) a.castSucc U.castSucc)))

theorem fiber_semantics {m : Nat} (env : Fin m → M.Carrier .set) (D mul objects maps r Or a U X : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (fiber D mul objects maps r Or a U X) ↔
      Fiber (env D) (env mul) (env objects) (env maps) (env r) (env Or) (env a) (env U) (env X) := by
  simp only [fiber,Fiber,Source.Formula.iff,Formula.Realize,ForcingSystemAvailability.carrier_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x => ⟨(h x).1,(h x).2⟩,fun h x => ⟨(h x).mp,(h x).mpr⟩⟩

theorem exists_fiber (hM : FirstOrder.Theory.Models M nativeZF)
    (D mul objects maps r Or a U : M.Carrier .set) :
    ∃ X, Fiber D mul objects maps r Or a U X := by
  let schema : Project.UnarySchema 7 := {
    body := ProjectSyntax.encode id (ForcingSystemAvailability.carrier (1 : Fin 8) 2 3 4 5 0 6 7)
    freeClosed := ProjectSyntax.freeClosed _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases D (Fin.cases mul (Fin.cases objects (Fin.cases maps (Fin.cases r (Fin.cases a (fun _ => U)))))),
    free := fun _ => Or }
  obtain ⟨X,hX⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env Or
  refine ⟨X,fun x => ?_⟩
  simpa only [schema,env,Project.UnarySchema.denote,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingSystemAvailability.carrier_semantics (M := M)] using! hX x

theorem fiber_bijection (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps r s Or Os a n c z f U V X Y : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hJ : ConditionalJoins D mul)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hSys : ForcingEligibleSystem.System D objects maps)
    (hr : PureKuratowski.PairMember M r Or objects) (hs : PureKuratowski.PairMember M s Os objects)
    (hc : (Project.FirstOrderSemantics.reduct M).mem c D) (hnc : Product mul n c a)
    (hSub : Sub D mul r n s) (hz : PureKuratowski.Code M z s r)
    (hf : PureKuratowski.PairMember M z f maps)
    (hU : ConeIdeal D mul a U) (hnU : (Project.FirstOrderSemantics.reduct M).mem n U)
    (hV : Contract D mul n U V)
    (hX : Fiber D mul objects maps r Or a U X) (hY : Fiber D mul objects maps s Os c V Y) :
    ∃ b, Injection Y X b ∧ ForcingEligibleRestriction.Restricts b f Y ∧
      ∀ x, (Project.FirstOrderSemantics.reduct M).mem x X →
        ∃ y, (Project.FirstOrderSemantics.reduct M).mem y Y ∧ PureKuratowski.PairMember M y x b := by
  have hn := hU.1 n hnU
  have hMap := hSys.1 s r Os Or z f hs hr hz hf
  have hInj := hSys.2.2.2.1 s r Os Or z f hs hr hz hf
  have hImage : ∀ y x, (Project.FirstOrderSemantics.reduct M).mem y Y →
      PureKuratowski.PairMember M y x f → (Project.FirstOrderSemantics.reduct M).mem x X := by
    intro y x hy hyx
    obtain ⟨hyOs,hVy⟩ := (hY y).mp hy
    have hxOr := hMap.2 y x hyx
    obtain ⟨Ux,hUx⟩ := ForcingSystemAvailability.exists_carrier hM D mul objects maps r x a
    have hUxIdeal := ForcingSystemAvailability.carrier_ideal hM hm hDiagrams hObj hS hMaps hSys hr hxOr hU.2.1 hUx
    have hnUx := (hUx n).mpr ⟨hn,⟨c,hc,hnc⟩,s,Os,z,f,y,hSub,hs,hz,hf,hyOs,hyx⟩
    have hContract := availability_sub hM hm hDiagrams hObj hS hMaps hSys hr hs hn hc hnc hSub hz hf hyx hUx hVy
    have he := ConstructionIdealContraction.eq_of_contract_eq hM hm hJ hUxIdeal hU hnUx hnU hContract hV rfl
    exact (hX x).mpr ⟨hxOr,he ▸ hUx⟩
  obtain ⟨b,hb⟩ := ZF.exists_restriction (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) f Y
  have hEdge : ForcingEligibleRestriction.Restricts b f Y := fun x y => (hb.2 x y).trans and_comm
  have hB : MapsTo Y X b := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro row hrow
      obtain ⟨y,x,hcode⟩ := hb.1 row hrow
      exact ⟨y,x,((hb.2 y x).mp ⟨row,hcode,hrow⟩).1,hcode⟩
    · intro y hy
      obtain ⟨x,hyx,_⟩ := hMap.1.2 y ((hY y).mp hy).1
      exact ⟨x,(hEdge y x).mpr ⟨hyx,hy⟩,
        fun x' hx' => ForcingConditionGraphs.function_unique hMap.1 ((hEdge y x').mp hx').1 hyx⟩
    · intro y x hyx
      obtain ⟨hyx,hy⟩ := (hEdge y x).mp hyx
      exact hImage y x hy hyx
  refine ⟨b,ForcingEligibleRestriction.restrict_injective hInj hEdge hB,hEdge,?_⟩
  intro x hx
  obtain ⟨_,hUx⟩ := (hX x).mp hx
  have hnAvail := ((hUx n).mp hnU).2.2
  obtain ⟨y,hy,hyx⟩ := (available_iff_at_sub hM hDiagrams hObj hMaps hs hSub hz hf).mp hnAvail
  obtain ⟨Vy,hVy⟩ := ForcingSystemAvailability.exists_carrier hM D mul objects maps s y c
  have hContract := availability_sub hM hm hDiagrams hObj hS hMaps hSys hr hs hn hc hnc hSub hz hf hyx hUx hVy
  have he := ConstructionIdealContraction.contract_unique hM hV hContract
  have hyY := (hY y).mpr ⟨hy,he.symm ▸ hVy⟩
  exact ⟨y,hyY,(hEdge y x).mpr ⟨hyx,hyY⟩⟩

end PPAC.Migration.ForcingSystemFibers
