/- Pinned ProbeWords.Path.letters_cardinal_le. Reuse the donor infinite-product
bound and native least-preimage injection; no choice of quotient representatives. -/
import PPAC.Migration.ConstructionProbeCones
import PPAC.Migration.ExistingCardinalBounds
import PPAC.Migration.ExistingOrdinalImage
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

namespace PPAC.Migration.ConstructionProbeCardinality
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Small Injection)
open ConstructionProbeLetters
set_option maxRecDepth 8192

/-- Bound the quotient by the least index of each nonempty fiber of its projection. -/
theorem indexed_quotient_bound (hM : FirstOrder.Theory.Models M nativeZF)
    {C L projection mu : M.Carrier .set}
    (hmu : (Project.FirstOrderSemantics.reduct M).IsOrdinal mu)
    (hC : Small C mu) (hp : MapsTo C L projection)
    (honto : ∀ c, (Project.FirstOrderSemantics.reduct M).mem c L →
      ∃ p, (Project.FirstOrderSemantics.reduct M).mem p C ∧ PureKuratowski.PairMember M p c projection) :
    Small L mu := by
  exact (ForcingSupportSize.native_small hM L mu).mpr
    (ExistingOrdinalImage.ordinal_image_bound_l (KuratowskiZF.interpretation hM) (ModelTransfer.project_models_iff.mp hM)
      hmu ((ForcingSupportSize.native_small hM C mu).mp hC) ((ForcingSupportSize.native_mapsTo hM C L projection).mp hp) honto)

theorem representatives_bound (hM : FirstOrder.Theory.Models M nativeZF) {w mu X Y C : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hX : (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) X mu)
    (hY : Small Y mu) (hC : Representatives X Y C) : Small C mu := by
  apply (ForcingSupportSize.native_small hM C mu).mpr
  apply ExistingCardinalBounds.infinite_product_l (KuratowskiZF.interpretation hM)
    (ModelTransfer.project_models_iff.mp hM) hw hmu hX ((ForcingSupportSize.native_small hM Y mu).mp hY)
  exact fun p => (hC p).trans ⟨fun ⟨i,x,hi,hx,c⟩ => ⟨i,hi,x,hx,c⟩,fun ⟨i,hi,x,hx,c⟩ => ⟨i,x,hi,hx,c⟩⟩

theorem letters_cardinal_le (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul F C L projection mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hD : Small D mu) (hC : Representatives w D C) (hL : Letters w D mul F C L)
    (hp : MapsTo C L projection) (hProjection : Projection w D mul F C projection) : Small L mu := by
  exact indexed_quotient_bound hM hmu.1.1 (representatives_bound hM hw hmu hmu.2 hD hC) hp
    (fun _ hc => projection_onto hL hProjection hc)

end PPAC.Migration.ConstructionProbeCardinality
