/- Pinned Models.ConcreteSystem: actual mu=(2^omega)^+ and K=mu.
Consume actual cardinal witnesses and existing full IdealTower; no supplied
mu, mu^omega=mu, regularity, omega1 bound, or independently chosen K remains.
The source Base geometry/countable carrier contract stays explicit here. -/
import PPAC.Migration.ConstructionConcreteCardinals

namespace PPAC.Migration.ConstructionConcreteTower
ppac_model M in_universe u
set_option maxRecDepth 8192

def Tower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u P c mu kappa B : M.Carrier .set) : Prop :=
  ConstructionConcreteCardinals.Parameters hM w P c mu ∧
    ConstructionIdealProbes.IdealTower hM w Q R top D mul e mark H C zero one u mu mu kappa B

theorem exists_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hD : ForcingSupportSize.Small D w) :
    ∃ P c mu kappa B, Tower hM w Q R top D mul e mark H C zero one u P c mu kappa B := by
  obtain ⟨P,c,mu,hParams⟩ := ConstructionConcreteCardinals.parameters_exists hM hChoice hw
  have hCopy := hParams
  obtain ⟨_,_,_,_,_,_,hMu,hPow,hOmegaOne⟩ := hCopy
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨wToMu,hWToMu⟩ := hMu.2
  obtain ⟨fromD,hFromD⟩ := (ForcingSupportSize.native_small hM D w).mp hD
  have hDmu := (ForcingSupportSize.native_small hM D mu).mpr
    (ZF.exists_compositionInjection hZF I hFromD hWToMu)
  obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF I mu
  have hKSmall := (ForcingSupportSize.native_small hM mu mu).mpr ⟨id,hId.1⟩
  obtain ⟨k,hk,_⟩ := hWToMu.1.2.2 zero hzw
  obtain ⟨kappa,B,hTower⟩ := ConstructionIdealProbes.exists_ideal_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw ⟨k,hk⟩ hMu hPow hDmu hKSmall hOmegaOne
  exact ⟨P,c,mu,kappa,B,hParams,hTower⟩




end PPAC.Migration.ConstructionConcreteTower
