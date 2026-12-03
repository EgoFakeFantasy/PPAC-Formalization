/- Pinned ProbePresentations.Word.transport: restrict the actual Raw transport
map to the existing reduced-word carrier. Native restriction, not a new word
encoding, supplies the graph. Multiplicativity is supplied by ConstructionProbeTransportHom. -/
import PPAC.Migration.ConstructionProbeRawTransportSyntax

namespace PPAC.Migration.ConstructionProbeWordTransport
ppac_model M in_universe u
open ConstructionProbeRawTransport
open ConstructionProbeWord (WordCarrier word_raw wordCarrier wordCarrier_freeClosed wordCarrier_semantics)
open ConstructionProbeAlphabetMap (DivisionReflection ConeMap ActionMap)
open ConstructionProbeLiftHom (PreservesProducts)
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (function_unique)
set_option maxRecDepth 8192

def WordGraph (w D S SN f g W H : M.Carrier .set) : Prop := ∀ q r,
  PureKuratowski.PairMember M q r H ↔
    (Project.FirstOrderSemantics.reduct M).mem q W ∧ Value w D S SN f g q r

theorem exists_transport (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero mul mulN A AN b fb f g W WN : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hf : Injection D N f) (hg : Injection S SN g)
    (hDiv : DivisionReflection D N mul mulN f) (hCone : ConeMap S SN A AN f g)
    (hPres : PreservesProducts mul mulN f) (hAct : ActionMap A AN f g)
    (hb : PureKuratowski.PairMember M b fb f)
    (hW : WordCarrier w D S mul A b W) (hWN : WordCarrier w N SN mulN AN fb WN) :
    ∃ H, Injection W WN H ∧ WordGraph w D S SN f g W H ∧
      ConstructorLaws w D N S SN zero f g H ∧ SimulationLaws w D N S SN zero mul mulN A AN f H := by
  obtain ⟨R,hR⟩ := ConstructionProbeRaw.exists_carrier hM hw D S
  obtain ⟨RN,hRN⟩ := ConstructionProbeRaw.exists_carrier hM hw N SN
  obtain ⟨F,hF,hGraph⟩ := ConstructionProbeRawTransportSyntax.exists_graph hM hf.1 hg.1 hR hRN
  obtain ⟨H,hRestr⟩ := ZF.exists_restriction (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) F W
  have hG : WordGraph w D S SN f g W H := fun q r =>
    (hRestr.2 q r).trans (and_congr_right (fun _ => hGraph q r))
  have hMap : MapsTo W WN H := by
    apply (ForcingSupportSize.native_mapsTo hM W WN H).mpr
    refine ⟨⟨hRestr.1,?_⟩,?_,?_⟩
    · intro q r r' hr hr'
      exact function_unique hF.1 ((hRestr.2 q r).mp hr).2 ((hRestr.2 q r').mp hr').2
    · intro q
      constructor
      · intro hq
        obtain ⟨r,hr,_⟩ := hF.1.2 q ((hR q).mpr (word_raw hW hq))
        exact ⟨r,(hRestr.2 q r).mpr ⟨hq,hr⟩⟩
      · rintro ⟨r,hr⟩
        exact ((hRestr.2 q r).mp hr).1
    · intro q hq
      obtain ⟨r,hr,_⟩ := hF.1.2 q ((hR q).mpr (word_raw hW hq))
      have hv := (hGraph q r).mp hr
      exact ⟨r,(hWN r).mpr ((reduced_transport hM hw hf.1 hg.1 hDiv hCone hb hv).mpr ((hW q).mp hq)),
        (hRestr.2 q r).mpr ⟨hq,hr⟩⟩
  refine ⟨H,⟨hMap,?_⟩,hG,?_,?_⟩
  · intro q q' r hq hq'
    exact value_injective hM hf hg ((hG q r).mp hq).2 ((hG q' r).mp hq').2
  · exact ⟨fun _ _ _ _ hfx hx hqr => transport_old hM hz hf.1 hx hfx ((hG _ _).mp hqr).2,
      fun _ _ _ _ _ _ hgs hcons ht hq => transport_cons hM hw hf.1 hg.1 hcons hgs
        ((hG _ _).mp ht).2 ((hG _ _).mp hq).2⟩
  · exact ⟨fun _ _ _ _ ha hqr =>
      ⟨headDiv_transport hM hw hz hzw hf.1 hg.1 hDiv hCone ha ((hG _ _).mp hqr).2,
        reduced_transport hM hw hf.1 hg.1 hDiv hCone ha ((hG _ _).mp hqr).2⟩,
      fun _ _ _ _ _ _ ha hqr hqr' hact => transport_oldAct hM hw hz hf.1 hg.1 hPres hAct ha
        ((hG _ _).mp hqr).2 ((hG _ _).mp hqr').2 hact⟩



open ConstructionProbeAlphabetMapSyntax (factorConservation factorConservation_freeClosed factorConservation_semantics
  alphabetSimulation alphabetSimulation_freeClosed alphabetSimulation_semantics)
open ConstructionProbeRawTransportSyntax (constructorLaws constructorLaws_freeClosed constructorLaws_semantics
  simulationLaws simulationLaws_freeClosed simulationLaws_semantics)

end PPAC.Migration.ConstructionProbeWordTransport
