/- Pinned MergerWords.Word.cardinal_le:648 / merger_cardinal_le:666.
Merger words are the EXISTING Raw carrier: reuse raw_cardinal_le unchanged.
The actual copies quotient is bounded via the EXISTING indexed_quotient_bound
(native ordinal least-preimages), not arbitrary choice of representatives. -/
import PPAC.Migration.ConstructionProbeWordCardinality
import PPAC.Migration.ConstructionMergerCopies

namespace PPAC.Migration.ConstructionMergerCardinality
ppac_model M in_universe u
open ForcingSupportSize (Small MapsTo)
set_option maxRecDepth 8192

theorem copies_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w n D mul P C L projection mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n w) (hD : Small D mu)
    (hC : ConstructionProbeLetters.Representatives n D C)
    (hL : ConstructionMergerCopies.Copies n D mul P C L) (hp : MapsTo C L projection)
    (hProjection : ConstructionMergerCopies.Projection n D mul P C projection) : Small L mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hnSmall : Small n mu := ForcingSupportSize.small_subset hM
    (fun i hi => (hw.isOrdinal hZF).transitive n hn i hi) ((ForcingSupportSize.native_small hM w mu).mpr hmu.2)
  have hprod : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) C n D := by
    intro p
    exact (hC p).trans ⟨fun ⟨i,x,hi,hx,hcode⟩ => ⟨i,hi,x,hx,hcode⟩,
      fun ⟨i,hi,x,hx,hcode⟩ => ⟨i,x,hi,hx,hcode⟩⟩
  have hBound := ExistingCardinalBounds.infinite_product_l (KuratowskiZF.interpretation hM)
    hZF hw hmu ((ForcingSupportSize.native_small hM n mu).mp hnSmall)
    ((ForcingSupportSize.native_small hM D mu).mp hD) hprod
  exact ConstructionProbeCardinality.indexed_quotient_bound hM hmu.1.1
    ((ForcingSupportSize.native_small hM C mu).mpr hBound) hp
    (fun _ hc => ConstructionMergerCopies.projection_onto hL hProjection hc)

/-- Source bound on the SAME actual Merger Word; no new carrier/encoding. -/
theorem merger_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w n D mul P C L projection W mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n w) (hD : Small D mu)
    (hC : ConstructionProbeLetters.Representatives n D C)
    (hL : ConstructionMergerCopies.Copies n D mul P C L) (hp : MapsTo C L projection)
    (hProjection : ConstructionMergerCopies.Projection n D mul P C projection)
    (hW : ConstructionProbeRaw.Carrier w D L W) : Small W mu :=
  ConstructionProbeWordCardinality.raw_cardinal_le hM hw hmu hD
    (copies_cardinal_le hM hw hmu hn hD hC hL hp hProjection) hW

end PPAC.Migration.ConstructionMergerCardinality
