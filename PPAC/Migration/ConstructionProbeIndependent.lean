/- Pinned MonoidRounds.ProbeData.probe_gate / independent, using the SAME
normal forms retained by ConstructionOperationSource and the actual tower.
The common-right-multiple quantifier ranges over the entire internal W. -/
import PPAC.Migration.ConstructionRoundSource
import PPAC.Migration.ConstructionProbeGates

namespace PPAC.Migration.ConstructionProbeIndependent
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction ConstructionProbeGates
open ConstructionProbeOldEmbedding
open ConstructionBaseMonoid (Divides)
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
set_option maxRecDepth 8192

/-- Instantiate the source suffix gate at the actual zero-index generator.
The same letter also gives the complete old profile, not just freshness. -/
theorem zero_gate (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero mark a b node W G unit gen S A E projection KG P ex : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hc : Conical D mul e)
    (hmark : (Project.FirstOrderSemantics.reduct M).mem mark D)
    (hPath : ConstructionProbePath.Path w D mul e zero a node)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D) (hbne : b ≠ e)
    (hSource : ConstructionOperationSource.Alpha w D mul e zero mark a node S A E projection)
    (hW : ConstructionProbeWord.WordCarrier w D S mul A b W)
    (hUnit : Old zero D e unit)
    (hG : ConstructionProbeWordMonoid.MultiplicationGraph hM w D S zero mul A b W E G)
    (hGen : ConstructionProbeGenerator.GeneratorGraph w D S unit KG)
    (hProbe : ConstructionProbeIndexedGenerators.ProbeGraph w projection e KG P)
    (hgen : PureKuratowski.PairMember M zero gen P) (hEx : Product mul a mark ex) :
    ∃ s, Cons w D S s unit gen ∧ Gate w D S zero mul A W G gen s ex ∧
      ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D →
        (HeadDiv w D S zero mul A x gen ↔ ConstructionProbeCones.InitialProfile w D mul node x) := by
  obtain ⟨I,K,factor,T,CRep,hAlpha,hCone,hK,hFactor,hT,hTerminal,hTarget,hExit,
    hRep,hProjectionMap,hLetters,hProjection,hAction⟩ := hSource
  obtain ⟨_,s,hproj,hsg⟩ := (hProbe zero gen).mp hgen
  have hCons := (hGen s gen).mp hsg
  obtain ⟨t,ht,_⟩ := hT.1.2 zero hzw
  have hta := ConstructionProbePath.terminal_zero hm hPath.1 hPath.2.2.1
    ((hTerminal zero t).mp ht).2
  subst t
  have hsa : PureKuratowski.PairMember M s a K :=
    (hTarget.1 zero e a s a hproj ht).mpr ((hm.1.2 a hPath.2.1 a).1.mpr rfl)
  have hexit := (hExit s ex).mpr ⟨a,hsa,hEx⟩
  have hexD := ConstructionProbeTransitions.product_closed hm hPath.2.1 hmark hEx
  have hUnitW := old_word hM hz hzw hW hUnit
  have hmW := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hm hAlpha hW hb hUnit hG
  have hGate := gate_of_suffix_intersection hM hw hz hzw hm hAlpha hW hb hG hUnit hCons hUnitW
    (ConstructionProbeGenerator.not_headDiv_unit hz hc hb hbne hUnit) hm.1.1
    ((hm.1.2 b hb b).2.mpr rfl) hexit ((hm.1.2 ex hexD ex).2.mpr rfl)
    (fun z hzW => and_iff_right ⟨z,hzW,(hmW.1.2 z hzW z).1.mpr rfl⟩)
  refine ⟨s,hCons,hGate,fun x hx => ?_⟩
  exact (headDiv_of_head_eq_some hM hw hz ⟨unit,hCons⟩).trans
    (hCone.2.2.2.2.2 x s hx hproj)

/-- Literal ProbeData.independent on the original chosen W/G/O/gen.
No restriction of z to old elements or externally finite words is made. -/
theorem independent (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero mark a b node W G unit O gen x ex ox oex z : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hc : Conical D mul e)
    (hmark : (Project.FirstOrderSemantics.reduct M).mem mark D)
    (hSource : ConstructionOperationSource.Probe hM w D mul e zero mark a b node W G unit O gen)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D) (hEx : Product mul a mark ex)
    (hox : PureKuratowski.PairMember M x ox O) (hoex : PureKuratowski.PairMember M ex oex O)
    (hzW : (Project.FirstOrderSemantics.reduct M).mem z W)
    (hxex : Divides D mul x ex) (hxa : ¬ Divides D mul x a) :
    (Divides W G ox z ∧ Divides W G gen z) ↔ Divides W G oex z := by
  obtain ⟨hPath,hb,hbne,S,A,E,projection,KG,P,hAlphaSource,hW,hUnit,hG,hOld,
    hKG,hGen,hP,hProbe,hgen⟩ := hSource
  obtain ⟨s,hCons,hGate,hProfile⟩ := zero_gate hM hw hz hzw hm hc hmark hPath hb hbne
    hAlphaSource hW hUnit hG hGen hProbe hgen hEx
  obtain ⟨I,K,factor,T,CRep,hAlpha,_⟩ := hAlphaSource
  have hox' := (hOld x ox).mp hox
  have hoex' := (hOld ex oex).mp hoex
  have hmW := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hm hAlpha hW hb hUnit hG
  have hgenW := hP.2 zero gen hgen
  have hNot : ¬ HeadDiv w D S zero mul A x gen := by
    intro h
    obtain ⟨i,n,hi,hin,hxn⟩ := (hProfile x hx).mp h
    obtain ⟨t,⟨n',hin',htD,hnt⟩⟩ := hPath.2.2.2.2 i hi
    have he := ForcingConditionGraphs.function_unique hPath.1.1 hin' hin
    subst n'
    exact hxa (divides_trans hm hx hxn ⟨t,htD,hnt⟩)
  have hInt := gate_old_intersection hM hw hz hGate ⟨unit,hCons⟩ hNot hzW
  have hxz := old_dvd_iff_headDiv hM hw hz hzw hm hAlpha hW hb hG hox' hzW
  have hexz := old_dvd_iff_headDiv hM hw hz hzw hm hAlpha hW hb hG hoex' hzW
  constructor
  · rintro ⟨h1,h2⟩
    exact hexz.mpr ((hInt.mp ⟨hxz.mp h1,h2⟩).2)
  · intro h
    have hexD := hoex'.1
    have hxx : Divides D mul x ex := hxex
    have hHeadEx : HeadDiv w D S zero mul A ex oex :=
      (headDiv_old_iff hz hoex').mpr ⟨e,hm.1.1,(hm.1.2 ex hexD ex).2.mpr rfl⟩
    have hoexW := old_word hM hz hzw hW hoex'
    have hgenex := ((hGate oex hoexW).mpr hHeadEx).1
    obtain ⟨v,hv,hxv⟩ := hxx
    obtain ⟨ov,hov⟩ := exists_old hM (zero := zero) hv
    have hoxex : Divides W G ox oex := ⟨ov,old_word hM hz hzw hW hov,
      old_mul hM hw hz hzw hm hAlpha hW hb hG hox' hov hoex' hxv⟩
    exact ⟨divides_trans hmW (old_word hM hz hzw hW hox') hoxex h,
      divides_trans hmW hgenW hgenex h⟩


/-- The complete cone equation, for all internal x and z. -/
def Independent (D mul a ex W G O gen : M.Carrier .set) : Prop :=
  ∀ x ox oex z, (Project.FirstOrderSemantics.reduct M).mem x D →
    PureKuratowski.PairMember M x ox O → PureKuratowski.PairMember M ex oex O →
    (Project.FirstOrderSemantics.reduct M).mem z W →
    Divides D mul x ex → ¬ Divides D mul x a →
    ((Divides W G ox z ∧ Divides W G gen z) ↔ Divides W G oex z)


/-- Consequence for the actual mapped request, preserving all chosen fields. -/
def Realized (N mulN markN f W G O gen a b node : M.Carrier .set) : Prop :=
  ∃ fa fb mapped, PureKuratowski.PairMember M a fa f ∧ PureKuratowski.PairMember M b fb f ∧
    ConstructionProbeMappedPath.NodeMap node f mapped ∧
    ∀ ex, Product mulN fa markN ex → Independent N mulN fa ex W G O gen

end PPAC.Migration.ConstructionProbeIndependent
