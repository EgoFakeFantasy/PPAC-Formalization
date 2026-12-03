import PPAC.Migration.ExistingCardinalBounds
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.Ord.FiniteSequenceParsing

import PPAC.Companion.YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

namespace PPAC.Migration.ExistingFiniteSequenceBounds
open YesMetaZFC SetTheory SetTheory.ZF SetTheory.Definitional.Project
open ExistingCardinalBounds
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/- Migration interfaces for the companion proofs from YesMetaZFC 7979336. -/
abbrev Fseq_space_d := @YesMetaZFC.SetTheory.Fseq_space_d

abbrev fseq_space_m := @YesMetaZFC.SetTheory.fseq_space_m

abbrev Fseq_pair_d := @YesMetaZFC.SetTheory.Fseq_pair_d

abbrev fseq_pair_m := @YesMetaZFC.SetTheory.fseq_pair_m

theorem fseq_pair_sat_l {d} (ρ : Env M d) (Q J L P x z : Term d) :
    Formula.satisfies ρ (fseq_pair_m (𝒞 := 𝒞) Q J L P x z) ↔
      Fseq_pair_d I (Q.eval ρ) (J.eval ρ) (L.eval ρ) (P.eval ρ) (x.eval ρ) (z.eval ρ) :=
  YesMetaZFC.SetTheory.fseq_pair_sat_l I ρ Q J L P x z

abbrev Fseq_snoc_d := @YesMetaZFC.SetTheory.Fseq_snoc_d

abbrev fseq_snoc_m := @YesMetaZFC.SetTheory.fseq_snoc_m

theorem fseq_snoc_sat_l {d} (ρ : Env M d) (Q J L m F z : Term d) :
    Formula.satisfies ρ (fseq_snoc_m (𝒞 := 𝒞) Q J L m F z) ↔
      Fseq_snoc_d I (Q.eval ρ) (J.eval ρ) (L.eval ρ) (m.eval ρ) (F.eval ρ) (z.eval ρ) :=
  YesMetaZFC.SetTheory.fseq_snoc_sat_l I ρ Q J L m F z

abbrev Fseq_at_d := @YesMetaZFC.SetTheory.Fseq_at_d

abbrev fseq_at_m := @YesMetaZFC.SetTheory.fseq_at_m

theorem fseq_at_sat_l (hE : Extensional M) {d} (ρ : Env M d) (X Q J H F z : Term d) :
    Formula.satisfies ρ (fseq_at_m (𝒞 := 𝒞) X Q J H F z) ↔
      Fseq_at_d I (X.eval ρ) (Q.eval ρ) (J.eval ρ) (H.eval ρ) (F.eval ρ) (z.eval ρ) :=
  YesMetaZFC.SetTheory.fseq_at_sat_l I hE ρ X Q J H F z

abbrev Fseq_step_d := @YesMetaZFC.SetTheory.Fseq_step_d

abbrev fseq_step_m := @YesMetaZFC.SetTheory.fseq_step_m

theorem fseq_step_sat_l (hE : Extensional M) {d} (ρ : Env M d) (κ X S Q J H K : Term d) :
    Formula.satisfies ρ (fseq_step_m (𝒞 := 𝒞) κ X S Q J H K) ↔
      Fseq_step_d I (κ.eval ρ) (X.eval ρ) (S.eval ρ) (Q.eval ρ) (J.eval ρ) (H.eval ρ) (K.eval ρ) :=
  YesMetaZFC.SetTheory.fseq_step_sat_l I hE ρ κ X S Q J H K

abbrev fseq_env_l := @YesMetaZFC.SetTheory.fseq_env_l

abbrev fseq_step_s := @YesMetaZFC.SetTheory.fseq_step_s

theorem fseq_op_l (hE : Extensional M) (κ X S Q J : M.Domain) :
    (fseq_step_s (𝒞 := 𝒞)).denote (fseq_env_l κ X S Q J) = Fseq_step_d I κ X S Q J :=
  YesMetaZFC.SetTheory.fseq_op_l I hE κ X S Q J

theorem fseq_space_exists_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω) (X : M.Domain) :
    ∃ S, Fseq_space_d I ω X S :=
  YesMetaZFC.SetTheory.ZF.fseq_space_exists_l I hZF hω X

theorem fseq_step_exists_l (hZF : M.Models ZF) (κ X S Q J H : M.Domain) :
    ∃ K, Fseq_step_d I κ X S Q J H K :=
  YesMetaZFC.SetTheory.ZF.fseq_step_exists_l I hZF κ X S Q J H

theorem fseq_recursion_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω) (κ X S Q J : M.Domain) :
    ∃ H, M.IsRecursiveSequence I (Fseq_step_d I κ X S Q J) H ω :=
  YesMetaZFC.SetTheory.ZF.fseq_recursion_l I hZF hω κ X S Q J

theorem fseq_at_zero_l (hE : Extensional M) {X Q J H n} (hd : M.IsDomainOf I n H)
    (hn : ∀ i, ¬ M.mem i n) (F z : M.Domain) :
    Fseq_at_d I X Q J H F z ↔ M.IsSetFunctionFromTo I F n X ∧ ∀ i, ¬ M.mem i z :=
  YesMetaZFC.SetTheory.fseq_at_zero_l I hE hd hn F z

theorem fseq_at_succ_l (hE : Extensional M) {X Q J H n m L}
    (hd : M.IsDomainOf I n H) (hH : M.IsSetFunction I H) (hm : M.IsOrdinal m)
    (hn : M.SuccessorOf n m) (hL : M.PairMember I m L H) (F z : M.Domain) :
    Fseq_at_d I X Q J H F z ↔ M.IsSetFunctionFromTo I F n X ∧ Fseq_snoc_d I Q J L m F z :=
  YesMetaZFC.SetTheory.fseq_at_succ_l I hE hd hH hm hn hL F z

theorem fseq_snoc_unique_l (hE : Extensional M) {Q J L m F z w}
    (hQ : M.IsSetFunction I Q) (hJ : M.IsSetFunction I J) (hL : M.IsSetFunction I L)
    (hF : M.IsSetFunction I F) (hz : Fseq_snoc_d I Q J L m F z) (hw : Fseq_snoc_d I Q J L m F w) : z = w :=
  YesMetaZFC.SetTheory.fseq_snoc_unique_l I hE hQ hJ hL hF hz hw

theorem fseq_snoc_injective_l (hE : Extensional M) {Q J L A X W κ m n F G z}
    (hQ : M.IsSetInjectionFromTo I Q X κ) (hJ : M.IsSetInjectionFromTo I J W κ)
    (hL : M.IsSetInjectionFromTo I L A κ) (hn : M.IsOrdinal n) (hs : M.SuccessorOf n m)
    (hF : M.IsSetFunctionFromTo I F n X) (hG : M.IsSetFunctionFromTo I G n X)
    (hz : Fseq_snoc_d I Q J L m F z) (hw : Fseq_snoc_d I Q J L m G z) : F = G :=
  YesMetaZFC.SetTheory.fseq_snoc_injective_l I hE hQ hJ hL hn hs hF hG hz hw

theorem fseq_snoc_total_l (hZF : M.Models ZF) {κ X W Q J L A m n F}
    (hW : M.IsCartesianProduct I W κ κ) (hQ : M.IsSetFunctionFromTo I Q X κ)
    (hJ : M.IsSetFunctionFromTo I J W κ) (hA : M.IsFunctionSpace I A m X)
    (hL : M.IsSetFunctionFromTo I L A κ) (hs : M.SuccessorOf n m) (hF : M.IsSetFunctionFromTo I F n X) :
    ∃ z, M.mem z κ ∧ Fseq_snoc_d I Q J L m F z :=
  YesMetaZFC.SetTheory.ZF.fseq_snoc_total_l I hZF hW hQ hJ hA hL hs hF

theorem fseq_numbering_l (hZF : M.Models ZF) {ω κ X S W Q J H}
    (hω : M.IsOmega ω) (hωκ : M.MemberSubset ω κ) (hS : Fseq_space_d I ω X S) (hW : M.IsCartesianProduct I W κ κ)
    (hQ : M.IsSetInjectionFromTo I Q X κ) (hJ : M.IsSetInjectionFromTo I J W κ)
    (hH : M.IsRecursiveSequence I (Fseq_step_d I κ X S Q J) H ω) :
    ∀ n, M.mem n ω → ∀ K, M.PairMember I n K H →
      ∃ A, M.IsFunctionSpace I A n X ∧ M.IsSetInjectionFromTo I K A κ :=
  YesMetaZFC.SetTheory.ZF.fseq_numbering_l I hZF hω hωκ hS hW hQ hJ hH

theorem fseq_bound_l (hZF : M.Models ZF) {ω κ X S} (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal I ω κ)
    (hX : M.CardinalLessOrEqual I X κ) (hS : Fseq_space_d I ω X S) : M.CardinalLessOrEqual I S κ :=
  YesMetaZFC.SetTheory.ZF.fseq_bound_l I hZF hω hκ hX hS


end PPAC.Migration.ExistingFiniteSequenceBounds
