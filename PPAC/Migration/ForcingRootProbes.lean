/- Fixed OrdinalChoice.rootProbes and DiagramPlacements.RootProbes.
Consume the SAME completed AllIdeals/final Row at the singleton unit ideal;
no new saturation history, probe oracle or foundation is introduced. -/
import PPAC.Migration.ForcingChoiceFailure

namespace PPAC.Migration.ForcingRootProbes
ppac_model M in_universe u
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ConstructionBaseMonoid (Divides)
open ConstructionProbeCones (JoinProperty)
open ForcingSupportSize (Injection Small)
open ForcingConcreteSystem (forcingRho)
set_option maxRecDepth 65536
set_option maxHeartbeats 400000

/-- Literal source RootProbes, with an actual internal graph as its family. -/
def RootProbes (K D mul unit mark : M.Carrier .set) : Prop :=
  ∀ b, (Project.FirstOrderSemantics.reduct M).mem b D → b ≠ unit →
    ∃ family, Injection K D family ∧
      (∀ i p, PureKuratowski.PairMember M i p family → Product mul p b mark) ∧
      ∀ i j p q, PureKuratowski.PairMember M i p family → PureKuratowski.PairMember M j q family →
        i ≠ j → JoinProperty D mul p q mark

private theorem divides_unit {D mul unit x : M.Carrier .set}
    (hc : Conical D mul unit)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D) (hd : Divides D mul x unit) : x = unit := by
  obtain ⟨z,hz,hprod⟩ := hd
  exact (hc x z hx hz hprod).1

/-- Instantiate the existing ideal probes at the actual singleton unit ideal. -/
theorem of_ideal_probes (hM : FirstOrder.Theory.Models M nativeZF)
    {K D mul unit mark history kappa H C incoming base : M.Carrier .set}
    (hm : LeftCancelMonoid D mul unit) (hc : Conical D mul unit)
    (hMark : (Project.FirstOrderSemantics.reduct M).mem mark D)
    (hRow : ConstructionTowerHistory.Row history kappa D mul unit mark H C incoming base kappa)
    (hIdeals : ConstructionIdealProbes.AllIdeals K history kappa) : RootProbes K D mul unit mark := by
  obtain ⟨singleton,hSingle⟩ := ForcingWithTopCarrier.exists_single hM unit
  have hee : Divides D mul unit unit := ⟨unit,hm.1.1,(hm.1.2 unit hm.1.1 unit).1.mpr rfl⟩
  have hU : ConstructionIdealProbes.ConeIdeal D mul unit singleton := by
    refine ⟨?_,hm.1.1,⟨unit,(hSingle unit).mpr rfl⟩,?_,?_,?_⟩
    · intro x hx
      exact ((hSingle x).mp hx).symm ▸ hm.1.1
    · intro x hx
      have ex := (hSingle x).mp hx
      exact ex.symm ▸ hee
    · intro x y hx hy hxy
      have ey := (hSingle y).mp hy
      have ex := divides_unit hc hx (ey ▸ hxy)
      exact (hSingle x).mpr ex
    · intro x y z hx hy hz hJoin
      have ex := (hSingle x).mp hx
      have ey := (hSingle y).mp hy
      have hzdiv : Divides D mul z unit := (hJoin unit hm.1.1).mp ⟨ex.symm ▸ hee,ey.symm ▸ hee⟩
      exact (hSingle z).mpr (divides_unit hc hz hzdiv)
  intro b hb hne
  obtain ⟨family,hFamily,hProfiles,hIndependent⟩ := hIdeals D mul unit mark H C incoming base unit b singleton hRow hb hne hU
  refine ⟨family,hFamily,?_,?_⟩
  · intro i p hip
    obtain ⟨exit,_,hExit,hProduct,_⟩ := hProfiles i p hip
    have e := (hm.1.2 mark hMark exit).1.mp hExit
    exact e ▸ hProduct
  · intro i j p q hip hjq hij
    obtain ⟨exit,hExit,hJoin⟩ := hIndependent i j p q hip hjq hij
    have e := (hm.1.2 mark hMark exit).1.mp hExit
    exact e ▸ hJoin

/-- SAME concrete-system witnesses, using source saturation index mu (slot13),
not the separate Cohen bit-coordinate kappa (slot14). -/
theorem on_core (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Fin 40 → M.Carrier .set) (hCore : ForcingConcreteSystem.Core hM env) :
    RootProbes (env 13) (env (forcingRho 0)) (env 18) (env 19) (env 20) ∧ ¬ Small (env 13) (env 39) := by
  obtain ⟨_,hm,_,_,_,_,_,_,_,_,_,hRow,_,_,_,_,hObject,_,_,hK,_,_,_,_,_,_,hKmu,_,hIdeals,_⟩ := hCore
  refine ⟨of_ideal_probes hM hm hObject.2.1 hObject.2.2.2.1 hRow hIdeals,?_⟩
  intro hmuW
  obtain ⟨f,hf⟩ := hKmu
  obtain ⟨g,hg⟩ := (ForcingSupportSize.native_small hM (env 13) (env 39)).mp hmuW
  exact hK ((ForcingSupportSize.native_small hM (env 14) (env 39)).mpr
    (ZF.exists_compositionInjection (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) hf hg))

end PPAC.Migration.ForcingRootProbes
