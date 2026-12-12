import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

import PPAC.Companion.YesMetaZFC.SetTheory.Card.InfiniteBound

namespace PPAC.Migration.ExistingCardinalBounds
open YesMetaZFC SetTheory SetTheory.ZF
open SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/- Migration interfaces for the companion proofs from YesMetaZFC 7979336. -/
theorem omega_skip_l (hZF : M.Models ZF) {ω i : M.Domain} (hω : M.IsOmega ω) (hi : M.mem i ω) :
    ∃ F, M.IsSetInjectionFromTo I F ω ω ∧ ∀ x, ¬ M.PairMember I x i F :=
  YesMetaZFC.SetTheory.ZF.omega_skip_l I hZF hω hi

theorem omega_not_le_finite_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∀ n, M.mem n ω → ¬ M.CardinalLessOrEqual I ω n :=
  YesMetaZFC.SetTheory.ZF.omega_not_le_finite_l I hZF hω

theorem omega_cardinal_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) : M.IsCardinal I ω :=
  YesMetaZFC.SetTheory.ZF.omega_cardinal_l I hZF hω

theorem omega_infinite_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) : M.IsInfiniteCardinal I ω ω := by
  obtain ⟨f,hf⟩ := ZF.exists_identityBijection hZF I ω
  exact ⟨omega_cardinal_l I hZF hω,f,hf.1⟩

theorem infinite_product_l (hZF : M.Models ZF) {ω κ X Y W} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hX : M.CardinalLessOrEqual I X κ) (hY : M.CardinalLessOrEqual I Y κ)
    (hW : M.IsCartesianProduct I W X Y) : M.CardinalLessOrEqual I W κ :=
  YesMetaZFC.SetTheory.ZF.infinite_product_l I hZF hω hκ hX hY hW


theorem infinite_union_two_l (hZF : M.Models ZF) {ω κ X Y U} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hX : M.CardinalLessOrEqual I X κ) (hY : M.CardinalLessOrEqual I Y κ)
    (hU : M.IsUnionOfTwo U X Y) : M.CardinalLessOrEqual I U κ := by
  classical
  obtain ⟨F, hF⟩ := hX
  obtain ⟨G, hG⟩ := hY
  have hwκ := hω.subset_limitOrdinal hZF
    (infiniteCardinal_isLimitOrdinal hZF I hω (omega_cardinal_l I hZF hω) hκ)
  obtain ⟨e, he, heω⟩ := hω.1.1
  obtain ⟨l, hl, hlω⟩ := hω.1.2 e heω
  have hne : e ≠ l := by intro hh; subst l; exact he e hl.predecessor_mem
  obtain ⟨W, hW⟩ := exists_cartesianProduct hZF I κ κ
  let ρ : Env M 5 := ((((⟨fun _ => F, fun _ => F⟩ : Env M 1).push G).push X).push e).push l
  let φ : BinarySchema 5 := {
    body := .disj (.conj (.mem (.bound 1) (.bound 4)) (.existsE
      (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 7)) (𝒞.code (.bound 1) (.bound 4) .newest))))
      (.conj (.neg (.mem (.bound 1) (.bound 4))) (.existsE
        (.conj (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 6)) (𝒞.code (.bound 1) (.bound 3) .newest)))) }
  have hφ x p : φ.denote ρ x p ↔
      (M.mem x X ∧ ∃ n, M.PairMember I x n F ∧ I.Codes p e n) ∨
      (¬ M.mem x X ∧ ∃ n, M.PairMember I x n G ∧ I.Codes p l n) := by
    simp only [BinarySchema.denote, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff]
    rfl
  obtain ⟨H, hH⟩ := exists_setInjectionFromTo_of_denote hZF I φ ρ (source := U) (target := W) (by
    intro x hx
    by_cases hxx : M.mem x X
    · obtain ⟨n, _, hxn⟩ := hF.1.2.2 x hxx
      obtain ⟨p, hp⟩ := I.total e n
      exact ⟨p, (hφ x p).mpr (Or.inl ⟨hxx, n, hxn, hp⟩)⟩
    · obtain ⟨n, _, hxn⟩ := hG.1.2.2 x (((hU x).mp hx).resolve_left hxx)
      obtain ⟨p, hp⟩ := I.total l n
      exact ⟨p, (hφ x p).mpr (Or.inr ⟨hxx, n, hxn, hp⟩)⟩) (by
    intro x _ p q hp hq
    rcases (hφ x p).mp hp with ⟨hx, n, hn, hp⟩ | ⟨hx, n, hn, hp⟩ <;>
      rcases (hφ x q).mp hq with ⟨hy, m, hm, hq⟩ | ⟨hy, m, hm, hq⟩
    · have he := hF.1.1.2 x n m hn hm
      subst m
      exact I.unique hp hq
    · exact False.elim (hy hx)
    · exact False.elim (hx hy)
    · have he := hG.1.1.2 x n m hn hm
      subst m
      exact I.unique hp hq) (by
    intro x p _ hp
    rcases (hφ x p).mp hp with ⟨_, n, hn, hp⟩ | ⟨_, n, hn, hp⟩
    · exact (hW p).mpr ⟨e, hwκ e heω, n, hF.1.output_mem_of_pairMember hn, hp⟩
    · exact (hW p).mpr ⟨l, hwκ l hlω, n, hG.1.output_mem_of_pairMember hn, hp⟩) (by
    intro x y p _ _ hx hy
    rcases (hφ x p).mp hx with ⟨_, n, hn, hp⟩ | ⟨_, n, hn, hp⟩ <;>
      rcases (hφ y p).mp hy with ⟨_, m, hm, hp'⟩ | ⟨_, m, hm, hp'⟩
    · obtain ⟨_, hnm⟩ := I.injective hp hp'
      subst m
      exact hF.2 x y n hn hm
    · exact False.elim (hne (I.injective hp hp').1)
    · exact False.elim (hne (I.injective hp hp').1.symm)
    · obtain ⟨_, hnm⟩ := I.injective hp hp'
      subst m
      exact hG.2 x y n hn hm)
  obtain ⟨J, hJ⟩ := exists_identityBijection hZF I κ
  obtain ⟨K, hK⟩ := infinite_product_l I hZF hω hκ ⟨J, hJ.1⟩ ⟨J, hJ.1⟩ hW
  exact exists_compositionInjection hZF I hH hK


end PPAC.Migration.ExistingCardinalBounds
