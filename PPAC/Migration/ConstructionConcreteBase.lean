/- Pinned Base.object / Models.ConcreteSystem.T.
Retain the exact EXISTING Base graph producer's actual function certificate;
reuse all completed Base mathematics and canonical_uniform. No new arithmetic,
choice, graph or recursion backend. -/
import PPAC.Migration.ConstructionConcreteTower
import PPAC.Migration.ConstructionBaseUniformMargin

namespace PPAC.Migration.ConstructionConcreteBase
ppac_model M in_universe u
open ConstructionBaseMonoid (AdditionGraph sumPair sumPair_semantics addition_unique)
set_option maxRecDepth 8192

-- Exact existing producer body; only its returned function certificate is retained.
theorem addition_with_graph (hM : FirstOrder.Theory.Models M nativeZF) {w : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) : ∃ mul pairs, AdditionGraph hM w mul ∧
      (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) pairs w w ∧
      (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) mul pairs w := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨pairs,hpairs⟩ := ZF.exists_cartesianProduct hZF I w w
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 :=
    { bound := fun _ => w, free := fun _ => w }
  obtain ⟨mul,hNative,he⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I sumPair env
    (source := pairs) (target := w) (by
      intro p hp
      obtain ⟨x,hx,y,hy,hp⟩ := (hpairs p).mp hp
      obtain ⟨z,hz,_⟩ := ZF.ordinalAddition_existsUnique hZF I x (hw.members_areOrdinals hZF y hy)
      exact ⟨z,(sumPair_semantics hM env p z).mpr ⟨x,hx,y,hy,hp,hz⟩⟩) (by
      intro p _ a b ha hb
      obtain ⟨x,hx,y,hy,hp,ha⟩ := (sumPair_semantics hM env p a).mp ha
      obtain ⟨x',_,y',_,hp',hb⟩ := (sumPair_semantics hM env p b).mp hb
      obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hp hp'
      exact addition_unique hM hw hy ha hb) (by
      intro p z _ hz
      obtain ⟨x,hx,y,hy,_,hz⟩ := (sumPair_semantics hM env p z).mp hz
      exact ZF.ordinalAddition_mem_omega hZF I hw hx hy hz)
  refine ⟨mul,pairs,?_,hpairs,hNative⟩
  intro x y z
  constructor
  · rintro ⟨p,hp,hpz⟩
    obtain ⟨x',hx,y',hy,hp',hz⟩ := (sumPair_semantics hM env p z).mp ((he p z).mp hpz).2
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hp hp'
    exact ⟨hx,hy,hz⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨p,hp⟩ := KuratowskiZF.exists_code hM x y
    exact ⟨p,hp,(he p z).mpr ⟨(hpairs p).mpr ⟨x,hx,y,hy,hp⟩,
      (sumPair_semantics hM env p z).mpr ⟨x,hx,y,hy,hp,hz⟩⟩⟩


def Base (hM : FirstOrder.Theory.Models M nativeZF)
    (w mul zero one two three Q R H C u top : M.Carrier .set) : Prop :=
  ConstructionBaseUniformMargin.Data hM w mul zero one two three Q R H C u top ∧
    ConstructionRoundFields.ObjectFields hM w Q R top w mul zero one H C

theorem exists_base (hM : FirstOrder.Theory.Models M nativeZF)
    {w : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) :
    ∃ mul zero one two three Q R H C u top, Base hM w mul zero one two three Q R H C u top := by
  obtain ⟨oldMul,zero,one,two,three,Q,R,H,C,u,top,hData⟩ := ConstructionBaseUniformMargin.exists_base hM hw
  obtain ⟨_,hz,_,_,hne,_,hd,hQ,hR,hHG,hCG,hHM,hCM,hCoords,hPrincipal,hTopR,hHB,hCB,_,_,hMargin,_⟩ := hData
  obtain ⟨mul,pairs,hAdd,hPairs,hNative⟩ := addition_with_graph hM hw
  have hZeroW : (Project.FirstOrderSemantics.reduct M).mem zero w := by
    obtain ⟨z,hz',hzw⟩ := hw.1.1
    have he := (ModelTransfer.extensionality hM).eq_of_same_members z zero
      (fun x => iff_of_false (hz' x) (hz x))
    exact he ▸ hzw
  have hm := ConstructionBaseMonoid.leftCancelMonoid hM hw hAdd hz hZeroW
  have hc := ConstructionBaseMonoid.conical hM hw hAdd hz
  have hj := ConstructionBaseMonoid.joins hM hw hAdd
  have hUniform := ConstructionBaseUniformMargin.base_uniform hM hw hd hQ hR hAdd hHG hCG hHM
  have hBase : ConstructionBaseUniformMargin.Data hM w mul zero one two three Q R H C u top :=
    ⟨hAdd,hz,hm,hc,hne,hj,hd,hQ,hR,hHG,hCG,hHM,hCM,hCoords,hPrincipal,hTopR,hHB,hCB,
      ConstructionBaseUniformMargin.base_height_order hM hw hd hQ hAdd hHG hHM hHB,
      ConstructionBasePointBound.base_point_bound hM hw hd hQ hAdd hHG hCG,hMargin,hUniform⟩
  have hRep : ConstructionProbeLetters.Representatives w w pairs := by
    intro p
    exact ⟨fun h => by obtain ⟨x,hx,y,hy,hp⟩ := (hPairs p).mp h; exact ⟨x,y,hx,hy,hp⟩,
      fun ⟨x,y,hx,hy,hp⟩ => (hPairs p).mpr ⟨x,hx,y,hy,hp⟩⟩
  have hMaps := (ForcingSupportSize.native_mapsTo hM pairs w mul).mpr hNative
  refine ⟨mul,zero,one,two,three,Q,R,H,C,u,top,hBase,hm,hc,
    ConstructionProbeSharedIntersections.conditionalJoins_of_joins hj,hd.1,hne,hHM,hHB,hCM,
    (fun x cost hxc => ⟨(hCB x cost hxc).1,(hCB x cost hxc).2.1⟩),hUniform,?_,pairs,hRep,hMaps⟩
  intro x y hx hy hxh hyh hxy hnot
  exact ConstructionProbeCostSupremum.canonical_uniform hM hw hQ hR hCM
    ((hR hx).mp (hHM.2 x hx hxh)) (hUniform x y hx hy hxh hyh hxy hnot)

def TowerData (hM : FirstOrder.Theory.Models M nativeZF)
    (w mul zero one two three Q R H C u top P c mu kappa B : M.Carrier .set) : Prop :=
  Base hM w mul zero one two three Q R H C u top ∧
    ConstructionConcreteTower.Tower hM w Q R top w mul zero one H C zero one u P c mu kappa B

theorem exists_tower_data (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) :
    ∃ mul zero one two three Q R H C u top P c mu kappa B,
      TowerData hM w mul zero one two three Q R H C u top P c mu kappa B := by
  obtain ⟨mul,zero,one,two,three,Q,R,H,C,u,top,hBase,hObj⟩ := exists_base hM hw
  have hCopy := hBase
  obtain ⟨_,hz,_,_,_,_,hd,hQ,hR,_,_,_,_,hCoordinates,hTop,_,_,_,_,_,_,_⟩ := hCopy
  have hZeroW : (Project.FirstOrderSemantics.reduct M).mem zero w := by
    obtain ⟨z,hz',hzw⟩ := hw.1.1
    have he := (ModelTransfer.extensionality hM).eq_of_same_members z zero
      (fun x => iff_of_false (hz' x) (hz x))
    exact he ▸ hzw
  obtain ⟨id,hId⟩ := ZF.exists_identityBijection (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) w
  have hCountable := (ForcingSupportSize.native_small hM w w).mpr ⟨id,hId.1⟩
  obtain ⟨P,c,mu,kappa,B,hTower⟩ := ConstructionConcreteTower.exists_tower hM hOrder hChoice
    hw hQ hR hCoordinates hd.2.2.2.1 hTop hObj hz hZeroW hCountable
  exact ⟨mul,zero,one,two,three,Q,R,H,C,u,top,P,c,mu,kappa,B,⟨hBase,hObj⟩,hTower⟩


def target {m : Nat} (w Q R top zero mu history kappa N mul unit mark H C incoming base : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionTowerHistory.row history kappa N mul unit mark H C incoming base kappa) (.conj
  (ConstructionRoundStepSyntax.objectFields w Q R top N mul unit mark H C) (.conj
  (ConstructionSaturationProbes.allProbes w mu zero history kappa) (.conj
  (ConstructionSaturationMergers.allMergers w history kappa) (.conj (ConstructionIdealProbes.allIdeals mu
  history kappa) (.conj (ConstructionSaturationComplement.complement mu N mul mark)
  (ConstructionSaturationCardinals.cardinalsF N mul mark mu)))))))




end PPAC.Migration.ConstructionConcreteBase
