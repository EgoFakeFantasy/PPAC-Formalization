/- Bridge the donor Choice public interface to the ALREADY accepted exact
selector/ordinal-enumeration proofs. No new choice or enumeration backend. -/
import PPAC.Migration.ExistingOrdinalEnumeration
namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} (h : M.Models ZFC)
include h
theorem models_zf_l : M.Models ZF := PPAC.Migration.ExistingSmallUnion.models_zf_l h
theorem selector_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (S : M.Domain) :
    ∃ C, ∀ T, M.MemberSubset T S → (∃ x, M.mem x T) →
      ∃ x, M.mem x T ∧ M.PairMember I T x C ∧
        ∀ y, M.mem y T → M.PairMember I T y C → y = x :=
  PPAC.Migration.ExistingSmallUnion.selector_l h I S
end YesMetaZFC.SetTheory.ZFC
