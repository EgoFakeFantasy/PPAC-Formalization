import PPAC.Companion.YesMetaZFC.SetTheory.Card.Omega
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

/-! # 原 ZF 内无限基数控制的积与并

两个已给出的单射足以构造积和并的单射。并集用零、一标记来源，再通过
内部 κ×κ 的典范编号压回 κ；整个构造只使用 ZF。
-/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem infinite_product_l (hZF : M.Models ZF) {ω κ X Y W} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hX : M.CardinalLessOrEqual I X κ) (hY : M.CardinalLessOrEqual I Y κ)
    (hW : M.IsCartesianProduct I W X Y) : M.CardinalLessOrEqual I W κ := by
  obtain ⟨S, hS⟩ := exists_cartesianProduct hZF I κ κ
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  obtain ⟨F, hF⟩ := exists_cartesianProductInjection hZF I hW hS hf hg
  have hωc := omega_cardinal_l I hZF hω
  obtain ⟨G, hG⟩ := cartesianSquare_cardinalLessOrEqual_of_selfMultiplication hZF I
    ⟨hκ.1, Structure.Equinumerous.refl hZF I κ⟩ hS (infiniteCardinal_selfMultiplication hZF I hω hωc hκ)
  exact exists_compositionInjection hZF I hF hG

end YesMetaZFC.SetTheory.ZF
