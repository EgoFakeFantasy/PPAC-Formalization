/- Pinned ConcreteSystem.labelFiberEmbedding/labelFiber_cardinal/
gluedLabel_cardinal:185-267. Use the existing actual IdealProbes and cardinal
bounds, literal label diagrams, native composition/inverse/Cantor-Bernstein,
and the actual component quotient. No symbolic fiber size is postulated. -/
import PPAC.Migration.ForcingLabelSystem
import YesMetaZFC.SetTheory.Card.CantorBernstein

namespace PPAC.Migration.ForcingLabelCardinality
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection Small)
open ForcingSystemFibers (Fiber)
open ForcingLabelSystem (Objects Maps Centers)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem profile_mem {D mul objects maps r Or a U X p j : M.Carrier .set}
    (hCenters : Centers D mul objects maps) (hr : PureKuratowski.PairMember M r Or objects)
    (hRange : ForcingSupportedNames.Range D r Or) (hF : Fiber D mul objects maps r Or a U X)
    (hU : ConstructionIdealProbes.ConeIdeal D mul a U)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p D) (hpj : PureKuratowski.PairMember M p j r)
    (hProfile : ∀ n, (Project.FirstOrderSemantics.reduct M).mem n D →
      ((ConstructionBaseMonoid.Divides D mul n a ∧ ConstructionBaseMonoid.Divides D mul n p) ↔
        (Project.FirstOrderSemantics.reduct M).mem n U)) : (Project.FirstOrderSemantics.reduct M).mem j X := by
  refine (hF j).mpr ⟨(hRange j).mpr ⟨p,hp,hpj⟩,?_⟩
  intro n
  constructor
  · intro hnU
    have hn := hU.1 n hnU
    obtain ⟨hna,hnp⟩ := (hProfile n hn).mpr hnU
    exact ⟨hn,hna,(hCenters r Or p j n hr hpj hn).mpr hnp⟩
  · rintro ⟨hn,hna,hnj⟩
    exact (hProfile n hn).mp ⟨hna,(hCenters r Or p j n hr hpj hn).mp hnj⟩

theorem fiber_embedding (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul diagrams objects maps K mark a b U r Or X : M.Carrier .set}
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObjects : Objects D diagrams objects)
    (hCenters : Centers D mul objects maps) (hr : PureKuratowski.PairMember M r Or objects)
    (hU : ConstructionIdealProbes.ConeIdeal D mul a U)
    (hProbes : ConstructionIdealProbes.IdealProbes K D mul mark a b U)
    (hF : Fiber D mul objects maps r Or a U X) :
    ∃ f, Injection K X f ∧ ∃ family, Injection K D family ∧
      ForcingConditionGraphs.CompositionGraph K r family f := by
  have hR := (hObjects r Or).mp hr
  have hrI := (hDiagrams r).mp hR.1
  obtain ⟨family,hFamily,hProfiles,_⟩ := hProbes
  obtain ⟨f,hf,hEdges⟩ := ZF.exists_compositionFunction (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) ((ForcingSupportSize.native_mapsTo hM K D family).mp hFamily.1)
    ((ForcingSupportSize.native_mapsTo hM D I r).mp hrI.1)
  have hComp : ForcingConditionGraphs.CompositionGraph K r family f := hEdges
  have hFMap : MapsTo K X f := by
    refine ⟨((ForcingSupportSize.native_mapsTo hM K I f).mpr hf).1,?_⟩
    intro k j hkj
    obtain ⟨_,p,hkp,hpj⟩ := (hComp k j).mp hkj
    obtain ⟨_,_,_,_,_,hProfile,_⟩ := hProfiles k p hkp
    exact profile_mem hCenters hr hR.2 hF hU (hFamily.1.2 k p hkp) hpj hProfile
  refine ⟨f,⟨hFMap,?_⟩,family,hFamily,hComp⟩
  intro k l j hkj hlj
  obtain ⟨_,p,hkp,hpj⟩ := (hComp k j).mp hkj
  obtain ⟨_,t,hlt,htj⟩ := (hComp l j).mp hlj
  have he := hrI.2 p t j hpj htj
  subst t
  exact hFamily.2 k l p hkp hlt

theorem fiber_small (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul diagrams objects maps mu a U r Or X : M.Carrier .set}
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObjects : Objects D diagrams objects)
    (hr : PureKuratowski.PairMember M r Or objects) (hF : Fiber D mul objects maps r Or a U X)
    (hD : Small D mu) : Small X mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  have hR := (hObjects r Or).mp hr
  have hrI := (hDiagrams r).mp hR.1
  have hRMap : MapsTo D Or r := ⟨hrI.1.1,fun x y hxy =>
    (hR.2 y).mpr ⟨x,ForcingConditionGraphs.function_input hrI.1.1 hxy,hxy⟩⟩
  have hBij : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo pair r D Or :=
    ⟨⟨(ForcingSupportSize.native_mapsTo hM D Or r).mp hRMap,hrI.2⟩,fun y hy => (hR.2 y).mp hy⟩
  obtain ⟨inverse,hInverse⟩ := ZF.exists_inverseBijection hZF pair hBij
  obtain ⟨inclusion,hInclusion⟩ := ZF.exists_inclusionInjection hZF pair (fun x hx => ((hF x).mp hx).1)
  obtain ⟨toD,hToD⟩ := ZF.exists_compositionInjection hZF pair hInclusion hInverse.1
  obtain ⟨toMu,hToMu⟩ := (ForcingSupportSize.native_small hM D mu).mp hD
  exact (ForcingSupportSize.native_small hM X mu).mpr (ZF.exists_compositionInjection hZF pair hToD hToMu)

theorem fiber_equinumerous (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul diagrams objects maps K mu mark a b U r Or X : M.Carrier .set}
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObjects : Objects D diagrams objects)
    (hCenters : Centers D mul objects maps) (hr : PureKuratowski.PairMember M r Or objects)
    (hU : ConstructionIdealProbes.ConeIdeal D mul a U)
    (hProbes : ConstructionIdealProbes.IdealProbes K D mul mark a b U)
    (hF : Fiber D mul objects maps r Or a U X) (hD : Small D mu)
    (hK : (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) K mu) :
    (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) X mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  obtain ⟨f,hf,_⟩ := fiber_embedding hM hDiagrams hObjects hCenters hr hU hProbes hF
  obtain ⟨kToMu,hKtoMu⟩ := hK
  obtain ⟨muToK,hMuToK⟩ := ZF.exists_inverseBijection hZF pair hKtoMu
  obtain ⟨lower,hLower⟩ := ZF.exists_compositionInjection hZF pair hMuToK.1
    ((ForcingSupportSize.native_injection hM K X f).mp hf)
  obtain ⟨upper,hUpper⟩ := (ForcingSupportSize.native_small hM X mu).mp (fiber_small hM hDiagrams hObjects hr hF hD)
  exact ZF.equinumerous_of_injections hZF pair hUpper hLower

end PPAC.Migration.ForcingLabelCardinality
