import PPAC.Migration.Internal.NaturalMultiplicationMonotone

/-! 非零公共乘数下的顺序反射与消去；不把零乘数误纳入等价。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationOrderLaws
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic
open NaturalMultiplicationSyntax (product)
open NaturalAdditionBounds (below)
open NaturalMultiplicationMonotone (monotone strict_monotone)

theorem left_monotone {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n x y : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hn : Derives Γ (.mem n w))
    (hx : Derives Γ (product w n a x)) (hy : Derives Γ (product w n b y)) (hl : Derives Γ (below a b)) : Derives Γ (below x y) :=
  monotone hZ w a b n x y hw ha hb hn (NaturalMultiplicationCommutative.commute hZ w n a x hw hn ha hx)
    (NaturalMultiplicationCommutative.commute hZ w n b y hw hn hb hy) hl
end PPAC.Migration.Internal.NaturalMultiplicationOrderLaws
