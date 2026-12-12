import PPAC.Migration.ForcingSupportSize
import PPAC.Migration.ExistingCardinalBounds

namespace PPAC.Migration.SmallCardinalBounds
ppac_model M in_universe u
open ForcingSupportSize (Small native_small)
variable (hM : FirstOrder.Theory.Models M nativeZF) {w mu X Y U : M.Carrier .set}

theorem union (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hx : Small X mu) (hy : Small Y mu) (hu : (Project.FirstOrderSemantics.reduct M).IsUnionOfTwo U X Y) :
    Small U mu :=
  (native_small hM U mu).mpr (ExistingCardinalBounds.infinite_union_two_l (KuratowskiZF.interpretation hM)
    (ModelTransfer.project_models_iff.mp hM) hw hmu ((native_small hM X mu).mp hx) ((native_small hM Y mu).mp hy) hu)

theorem product (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hx : Small X mu) (hy : Small Y mu)
    (hp : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) U X Y) :
    Small U mu :=
  (native_small hM U mu).mpr (ExistingCardinalBounds.infinite_product_l (KuratowskiZF.interpretation hM)
    (ModelTransfer.project_models_iff.mp hM) hw hmu ((native_small hM X mu).mp hx) ((native_small hM Y mu).mp hy) hp)

end PPAC.Migration.SmallCardinalBounds
