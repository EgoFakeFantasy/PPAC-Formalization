/- Pinned ProbePresentations.Path.simulation_old/simulation_probe and their
assembly with simulation_conservative. Use the actual old, generator, indexed
probe and Word graphs, not an arbitrary map satisfying the desired equations.
Consumer: Construction.ConservativeCells.Probe.simulation. -/
import PPAC.Migration.ConstructionProbeConservativeSimulation
import PPAC.Migration.ConstructionProbeIndexedGeneratorsSyntax

namespace PPAC.Migration.ConstructionProbeSimulation
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction ConstructionProbeGates
open ConstructionProbeWord (WordCarrier word_raw)
open ConstructionProbeOldEmbedding (OldGraph old_dvd_iff_headDiv)
open ConstructionProbeWordMonoid (MultiplicationGraph)
open ConstructionProbeAlphabet (Alphabet)
open ConstructionProbeAlphabetMap (AlphabetSimulation FactorConservation DivisionReflection)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionProbeLiftHom (PreservesProducts)
open ConstructionProbeWordTransport (WordGraph)
open ForcingDiagramPoset (LeftCancelMonoid)
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (function_input)
open ConstructionProbeGenerator (GeneratorGraph)
open ConstructionProbeIndexedGenerators (ProbeGraph)
set_option maxRecDepth 8192

theorem simulation_old (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero f g H W WN O ON x fx q Q : M.Carrier .set}
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hf : MapsTo D N f) (hH : MapsTo W WN H) (hOmap : MapsTo D W O)
    (hGraph : WordGraph w D S SN f g W H) (hO : OldGraph zero D O) (hON : OldGraph zero N ON)
    (hfx : PureKuratowski.PairMember M x fx f) (hq : PureKuratowski.PairMember M x q O)
    (hQ : PureKuratowski.PairMember M fx Q ON) : PureKuratowski.PairMember M q Q H := by
  obtain ⟨R,hR,_⟩ := hH.1.2 q (hOmap.2 x q hq)
  have hOld := ConstructionProbeRawTransport.transport_old hM hz hf ((hO x q).mp hq) hfx ((hGraph q R).mp hR).2
  exact (old_unique hM hOld ((hON fx Q).mp hQ)) ▸ hR

theorem simulation_generator (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN f g H W WN unit unitN K KN s t q Q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hf : MapsTo D N f) (hg : MapsTo S SN g) (hH : MapsTo W WN H)
    (hGraph : WordGraph w D S SN f g W H) (hUnit : PureKuratowski.PairMember M unit unitN H)
    (hK : MapsTo S W K) (hGen : GeneratorGraph w D S unit K) (hGenN : GeneratorGraph w N SN unitN KN)
    (hst : PureKuratowski.PairMember M s t g) (hq : PureKuratowski.PairMember M s q K)
    (hQ : PureKuratowski.PairMember M t Q KN) : PureKuratowski.PairMember M q Q H := by
  obtain ⟨R,hR,_⟩ := hH.1.2 q (hK.2 s q hq)
  have hCons := ConstructionProbeRawTransport.transport_cons hM hw hf hg ((hGen s q).mp hq) hst
    ((hGraph unit unitN).mp hUnit).2 ((hGraph q R).mp hR).2
  exact (cons_unique hM hw hCons ((hGenN t Q).mp hQ)) ▸ hR

theorem simulation_probe (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN f g H W WN e eN unit unitN K KN projection projectionN P PN i q Q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hf : MapsTo D N f) (hg : MapsTo S SN g) (hH : MapsTo W WN H)
    (hGraph : WordGraph w D S SN f g W H) (hUnit : PureKuratowski.PairMember M unit unitN H)
    (hK : MapsTo S W K) (hGen : GeneratorGraph w D S unit K) (hGenN : GeneratorGraph w N SN unitN KN)
    (hLetters : ConstructionProbeLettersMap.Graph S projection projectionN f g)
    (hOne : PureKuratowski.PairMember M e eN f)
    (hP : ProbeGraph w projection e K P) (hPN : ProbeGraph w projectionN eN KN PN)
    (hq : PureKuratowski.PairMember M i q P) (hQ : PureKuratowski.PairMember M i Q PN) :
    PureKuratowski.PairMember M q Q H := by
  obtain ⟨_,s,his,hsq⟩ := (hP i q).mp hq
  obtain ⟨_,t,hit,htQ⟩ := (hPN i Q).mp hQ
  have hst := (hLetters s t).mpr ⟨function_input hK.1 hsq,i,e,eN,his,hOne,hit⟩
  exact simulation_generator hM hw hf hg hH hGraph hUnit hK hGen hGenN hst hsq htQ

def EndpointLaws (f H O ON P PN : M.Carrier .set) : Prop :=
  (∀ x fx q Q, PureKuratowski.PairMember M x fx f → PureKuratowski.PairMember M x q O →
    PureKuratowski.PairMember M fx Q ON → PureKuratowski.PairMember M q Q H) ∧
  (∀ i q Q, PureKuratowski.PairMember M i q P → PureKuratowski.PairMember M i Q PN →
    PureKuratowski.PairMember M q Q H)

theorem exists_simulation (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero mul mulN A AN b fb f g W WN E EN e eN I IN G GN unit unitN O ON projection projectionN K KN P PN : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hmN : LeftCancelMonoid N mulN eN)
    (hAlpha : Alphabet D mul e S I A E) (hAlphaN : Alphabet N mulN eN SN IN AN EN)
    (hf : Conservative D N mul mulN f) (hPres : PreservesProducts mul mulN f)
    (hAlphabet : AlphabetSimulation S SN A AN E EN f g) (hb : PureKuratowski.PairMember M b fb f) (hOne : PureKuratowski.PairMember M e eN f)
    (hW : WordCarrier w D S mul A b W) (hWN : WordCarrier w N SN mulN AN fb WN)
    (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hGN : MultiplicationGraph hM w N SN zero mulN AN fb WN EN GN)
    (hUnit : Old zero D e unit) (hUnitN : Old zero N eN unitN)
    (hO : OldGraph zero D O) (hON : OldGraph zero N ON)
    (hJ : ConditionalJoins D mul) (hA : Conservative D W mul G O) (hC : Conservative N WN mulN GN ON)
    (hK : MapsTo S W K) (hGen : GeneratorGraph w D S unit K) (hGenN : GeneratorGraph w N SN unitN KN)
    (hLetters : ConstructionProbeLettersMap.Graph S projection projectionN f g)
    (hP : ProbeGraph w projection e K P) (hPN : ProbeGraph w projectionN eN KN PN) :
    ∃ H, WordGraph w D S SN f g W H ∧ PreservesProducts G GN H ∧
      PureKuratowski.PairMember M unit unitN H ∧ Conservative W WN G GN H ∧ EndpointLaws f H O ON P PN := by
  obtain ⟨H,hGraph,hMul,hOneH,hCons⟩ := ConstructionProbeConservativeSimulation.exists_transport_conservative hM
    hw hz hzw hm hmN hAlpha hAlphaN hf hPres hAlphabet hb hOne hW hWN hG hGN hUnit hUnitN hO hON hJ hA hC
  refine ⟨H,hGraph,hMul,hOneH,hCons,?_,?_⟩
  · intro x fx q Q hfx hq hQ
    exact simulation_old hM hz hf.1.1 hCons.1.1 hA.1.1 hGraph hO hON hfx hq hQ
  · intro i q Q hq hQ
    exact simulation_probe hM hw hf.1.1 hAlphabet.1.1 hCons.1.1 hGraph hOneH hK hGen hGenN hLetters hOne hP hPN hq hQ



end PPAC.Migration.ConstructionProbeSimulation
