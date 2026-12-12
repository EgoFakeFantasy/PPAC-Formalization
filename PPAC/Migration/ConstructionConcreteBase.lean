/- Pinned Base.object / Models.ConcreteSystem.T.
Retain the exact EXISTING Base graph producer's actual function certificate;
reuse all completed Base mathematics and canonical_uniform. No new arithmetic,
choice, graph or recursion backend. -/
import PPAC.Migration.ConstructionConcreteTower
import PPAC.Migration.ConstructionBaseUniformMargin

namespace PPAC.Migration.ConstructionConcreteBase
ppac_model M in_universe u
open ConstructionBaseMonoid (AdditionGraph)
set_option maxRecDepth 8192

model_theorem addition_with_graph ⟪modelOmega⟫ : ∃ mul pairs, AdditionGraph hM w mul ∧
      (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) pairs w w ∧
      (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) mul pairs w :=
  ConstructionBaseMonoid.addition_with_graph hM hw

def Base (hM : FirstOrder.Theory.Models M nativeZF)
    (w mul zero one two three Q R H C u top : M.Carrier .set) : Prop :=
  ConstructionBaseUniformMargin.Data hM w mul zero one two three Q R H C u top ∧
    ConstructionRoundFields.ObjectFields hM w Q R top w mul zero one H C

model_theorem exists_base ⟪modelOmega⟫ :
    ∃ mul zero one two three Q R H C u top, Base hM w mul zero one two three Q R H C u top := by
  obtain ⟨mul,pairs,hAdd,hPairs,hNative⟩ := addition_with_graph hM hw
  obtain ⟨zero,one,two,three,Q,R,H,C,u,top,hBase⟩ :=
    ConstructionBaseUniformMargin.base_for_addition hM hw hAdd
  have fields := hBase
  obtain ⟨_,_,hm,hc,hne,hj,hd,hQ,hR,_,_,hHM,hCM,_,_,_,hHB,hCB,_,_,_,hUniform⟩ := fields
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

model_theorem exists_tower_data ⟪orderedModelWithDirectedChoice⟫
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
