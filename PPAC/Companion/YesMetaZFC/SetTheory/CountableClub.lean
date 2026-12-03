import PPAC.Companion.YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 内部可数子集上的闭无界集

闭性消费沿内部 ω 编码的递增序列，所有成员、并与可数性均是模型中的实际集合。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Cc_union_d (f N : M.Domain) : Prop :=
  ∀ x, M.mem x N ↔ ∃ i A, M.PairMember I i A f ∧ M.mem x A

def cc_union_m (𝒞 : OrderedPairConvention) {n} (f N : Term n) : Formula 1 n :=
  .forallE (.iff (.mem .newest N.weaken) (.existsE (.existsE
    (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest f.weaken.weaken.weaken) (.mem (.bound 2) .newest)))))
derive_free_closed cc_union_m

def Cc_increasing_d (f : M.Domain) : Prop := ∀ i j A B,
  M.mem i j → M.PairMember I i A f → M.PairMember I j B f → M.MemberSubset A B

def cc_increasing_m (𝒞 : OrderedPairConvention) {n} (f : Term n) : Formula 1 n :=
  .forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound 3) (.bound 2))
    (.imp (Formula.orderedPairMem 𝒞 (.bound 3) (.bound 1) f.weaken.weaken.weaken.weaken)
      (.imp (Formula.orderedPairMem 𝒞 (.bound 2) .newest f.weaken.weaken.weaken.weaken)
        (Formula.subset (.bound 1) .newest)))))))
derive_free_closed cc_increasing_m

structure Cc_club_d (ω X C : M.Domain) : Prop where
  members : ∀ N, M.mem N C → M.MemberSubset N X ∧ M.CardinalLessOrEqual I N ω
  unbounded : ∀ A, M.MemberSubset A X → M.CardinalLessOrEqual I A ω → ∃ N, M.mem N C ∧ M.MemberSubset A N
  closed : ∀ f N, M.IsSetFunctionFromTo I f ω C → Cc_increasing_d I f → Cc_union_d I f N → M.mem N C

def cc_club_m (𝒞 : OrderedPairConvention) {n} (ω X C : Term n) : Formula 1 n :=
  .conj (Formula.forallMem C (.conj (Formula.subset .newest X.weaken) (Formula.cardinalLessOrEqual 𝒞 .newest ω.weaken)))
    (.conj (.forallE (.imp (Formula.subset .newest X.weaken)
      (.imp (Formula.cardinalLessOrEqual 𝒞 .newest ω.weaken) (.existsE (.conj (.mem .newest C.weaken.weaken)
        (Formula.subset (.bound 1) .newest))))))
      (.forallE (.forallE (.imp (Formula.isFunctionFromTo 𝒞 (.bound 1) ω.weaken.weaken C.weaken.weaken)
        (.imp (cc_increasing_m 𝒞 (.bound 1)) (.imp (cc_union_m 𝒞 (.bound 1) .newest) (.mem .newest C.weaken.weaken)))))))
derive_free_closed cc_club_m

end YesMetaZFC.SetTheory
