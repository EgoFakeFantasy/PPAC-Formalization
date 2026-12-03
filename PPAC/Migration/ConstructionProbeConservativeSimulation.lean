/- Pinned ProbePresentations.Word.transport_conservative:572-587.
Builds all four fields from the actual transported Word graph and the source
factor/common-below proofs. The existence endpoint constructs H via the already
proved transportHom, rather than assuming its conservative simulation. -/
import PPAC.Migration.ConstructionProbeTransportCommon

namespace PPAC.Migration.ConstructionProbeConservativeSimulation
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
set_option maxRecDepth 8192

theorem transport_conservative (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero mul mulN A AN b fb f g H W WN E EN e eN I IN G GN unit unitN O ON : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hmN : LeftCancelMonoid N mulN eN)
    (hAlpha : Alphabet D mul e S I A E) (hAlphaN : Alphabet N mulN eN SN IN AN EN)
    (hf : Conservative D N mul mulN f) (hPres : PreservesProducts mul mulN f)
    (hAlphabet : AlphabetSimulation S SN A AN E EN f g) (hb : PureKuratowski.PairMember M b fb f)
    (hW : WordCarrier w D S mul A b W) (hWN : WordCarrier w N SN mulN AN fb WN)
    (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hGN : MultiplicationGraph hM w N SN zero mulN AN fb WN EN GN)
    (hUnit : Old zero D e unit) (hUnitN : Old zero N eN unitN)
    (hH : Injection W WN H) (hGraph : WordGraph w D S SN f g W H) (hMul : PreservesProducts G GN H)
    (hO : OldGraph zero D O) (hON : OldGraph zero N ON)
    (hJ : ConditionalJoins D mul) (hA : Conservative D W mul G O) (hC : Conservative N WN mulN GN ON) :
    Conservative W WN G GN H := by
  have hFactors := ConstructionProbeTransportFactors.factor_conservation hM hw hz hzw hm hmN hAlpha hAlphaN
    hf hPres hAlphabet hb hW hWN hG hGN hUnit hUnitN hH hGraph hMul hO hON hJ hA hC
  have hDiv := ConstructionProbeTransportFactors.transport_dvd_iff hM hw hz hzw hm hmN hAlpha hAlphaN
    hf hPres hAlphabet hb hW hWN hG hGN hUnit hUnitN hH hGraph hMul hO hON hJ hA hC
  have hBelow := ConstructionProbeTransportCommon.transport_common_below hM hw hz hzw hm hmN hAlpha hAlphaN
    hf hPres hAlphabet hb hW hWN hG hGN hUnit hUnitN hH.1 hGraph hO hON hJ hA hC
  have hmW := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hm hAlpha hW (function_input hf.1.1.1 hb) hUnit hG
  have hmWN := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hmN hAlphaN hWN (hf.1.1.2 b fb hb) hUnitN hGN
  refine ⟨hH,hFactors,?_,?_⟩
  · intro x y j X Y J hX hY hJmap hJoin q hq
    constructor
    · rintro ⟨hxq,hyq⟩
      obtain ⟨k,K,hk,hK,hxk,hyk,hKq⟩ := hBelow x (word_raw hW (function_input hH.1.1 hX)) y X Y q hX hY hq hxq hyq
      exact divides_trans hmWN (hH.1.2 j J hJmap) ((hDiv j k J K hJmap hK).mpr ((hJoin k hk).mp ⟨hxk,hyk⟩)) hKq
    · intro hJq
      have hjW := function_input hH.1.1 hJmap
      have hxyj := (hJoin j hjW).mpr ⟨unit,hmW.1.1,((hmW.1.2 j hjW j).2).mpr rfl⟩
      exact ⟨divides_trans hmWN (hH.1.2 x X hX) ((hDiv x j X J hX hJmap).mpr hxyj.1) hJq,
        divides_trans hmWN (hH.1.2 y Y hY) ((hDiv y j Y J hY hJmap).mpr hxyj.2) hJq⟩
  · intro x y X Y hX hY hCommon
    obtain ⟨q,hq,hxq,hyq⟩ := hCommon
    obtain ⟨j,J,hj,_,hxj,hyj,_⟩ := hBelow x (word_raw hW (function_input hH.1.1 hX)) y X Y q hX hY hq hxq hyq
    exact ⟨j,hj,hxj,hyj⟩

theorem exists_transport_conservative (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero mul mulN A AN b fb f g W WN E EN e eN I IN G GN unit unitN O ON : M.Carrier .set}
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
    (hJ : ConditionalJoins D mul) (hA : Conservative D W mul G O) (hC : Conservative N WN mulN GN ON) :
    ∃ H, WordGraph w D S SN f g W H ∧ PreservesProducts G GN H ∧
      PureKuratowski.PairMember M unit unitN H ∧ Conservative W WN G GN H := by
  obtain ⟨H,hH,hGraph,hMul,hOneH,_⟩ := ConstructionProbeTransportHom.exists_transport_hom hM hw hz hzw hm hmN hAlpha hAlphaN
    hf.1 hPres hf.2.1 hAlphabet hb hOne hW hWN hG hGN hUnit hUnitN
  exact ⟨H,hGraph,hMul,hOneH,transport_conservative hM hw hz hzw hm hmN hAlpha hAlphaN hf hPres hAlphabet hb
    hW hWN hG hGN hUnit hUnitN hH hGraph hMul hO hON hJ hA hC⟩


end PPAC.Migration.ConstructionProbeConservativeSimulation
