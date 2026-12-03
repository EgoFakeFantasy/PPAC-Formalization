/- Pinned OpenAI ProbeWords.Raw.cardinal_le and Path.extension_cardinal_le.
The Raw encoding already is (internal finite sequence, terminal old element).
Reuse YesMetaZFC's existing finite-sequence bound; Word is the actual reduced
subset, and the existing path-letter quotient supplies the alphabet bound. -/
import PPAC.Migration.ExistingFiniteSequenceBounds
import PPAC.Migration.ConstructionProbeCardinality
import PPAC.Migration.ConstructionProbeWord

namespace PPAC.Migration.ConstructionProbeWordCardinality
ppac_model M in_universe u
open ForcingSupportSize (Small MapsTo)
open ConstructionProbeRaw ConstructionProbeWord ConstructionProbeLetters
set_option maxRecDepth 8192

/-- The source Raw.code bound, using the existing internal code representation. -/
theorem raw_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S R mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hS : Small S mu) (hR : Carrier w D S R) : Small R mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨Q,hQ⟩ := ExistingFiniteSequenceBounds.fseq_space_exists_l I hZF hw S
  have hQiff (f) : (Project.FirstOrderSemantics.reduct M).mem f Q ↔ FiniteSequence w S f := by
    refine (hQ f).trans ?_
    exact exists_congr (fun n => and_congr_right (fun _ => (ForcingSupportSize.native_mapsTo hM n S f).symm))
  have hprod : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct I R Q D := by
    intro q
    refine (hR q).trans ?_
    exact ⟨fun ⟨f,x,hf,hx,hcode⟩ => ⟨f,(hQiff f).mpr hf,x,hx,hcode⟩,
      fun ⟨f,hf,x,hx,hcode⟩ => ⟨f,x,(hQiff f).mp hf,hx,hcode⟩⟩
  have hQsmall := ExistingFiniteSequenceBounds.fseq_bound_l I hZF hw hmu
    ((ForcingSupportSize.native_small hM S mu).mp hS) hQ
  exact (ForcingSupportSize.native_small hM R mu).mpr
    (ExistingCardinalBounds.infinite_product_l I hZF hw hmu hQsmall
      ((ForcingSupportSize.native_small hM D mu).mp hD) hprod)

/-- Source subtype inclusion; no assumed size bound for reduced words. -/
theorem word_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S mul A b W mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hS : Small S mu) (hW : WordCarrier w D S mul A b W) : Small W mu := by
  obtain ⟨R,hR⟩ := ConstructionProbeRaw.exists_carrier hM hw D S
  exact ForcingSupportSize.small_subset hM (fun q hq => (hR q).mpr (word_raw hW hq))
    (raw_cardinal_le hM hw hmu hD hS hR)

/-- Original extension bound: derive the letter bound from the path quotient,
then use the actual Word carrier. No cardinal premise on the extension. -/
theorem extension_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul F C S projection A b W mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hC : Representatives w D C) (hS : Letters w D mul F C S)
    (hp : MapsTo C S projection) (hProjection : Projection w D mul F C projection)
    (hW : WordCarrier w D S mul A b W) : Small W mu :=
  word_cardinal_le hM hw hmu hD
    (ConstructionProbeCardinality.letters_cardinal_le hM hw hmu hD hC hS hp hProjection) hW

end PPAC.Migration.ConstructionProbeWordCardinality
