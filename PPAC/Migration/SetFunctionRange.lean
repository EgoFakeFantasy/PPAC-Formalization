import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

namespace PPAC.Migration.SetFunctionRange
open YesMetaZFC SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {C : OrderedPairConvention} {I : C.Interpretation M}
variable {f D B R : M.Domain}

/-- An edge into the exact range already has its input in the source. -/
theorem read (hf : M.IsSetFunctionFromTo I f D B) (hr : M.IsRangeOf I R f) (y : M.Domain) :
    M.mem y R ↔ ∃ x, M.mem x D ∧ M.PairMember I x y f := by
  refine ⟨fun hy => ?_, fun ⟨x, _, hxy⟩ => (hr y).mpr ⟨x, hxy⟩⟩
  obtain ⟨x, hxy⟩ := (hr y).mp hy
  exact ⟨x, hf.input_mem_of_pairMember hxy, hxy⟩

/-- The same internal graph is a surjection onto its range, contained in the old target. -/
theorem factor (hf : M.IsSetFunctionFromTo I f D B) (hr : M.IsRangeOf I R f) :
    M.IsSetFunctionFromTo I f D R ∧ M.IsSetSurjectiveOnto I f D R ∧ M.MemberSubset R B := by
  refine ⟨⟨hf.1, hf.2.1, ?_⟩, fun y => (read hf hr y).mp, ?_⟩
  · intro x hx
    obtain ⟨y, _, hxy⟩ := hf.2.2 x hx
    exact ⟨y, (hr y).mpr ⟨x, hxy⟩, hxy⟩
  · intro y hy
    obtain ⟨_, hxy⟩ := (hr y).mp hy
    exact hf.output_mem_of_pairMember hxy

theorem exists_factor (hZF : M.Models ZF) (hf : M.IsSetFunctionFromTo I f D B) :
    ∃ R, M.IsRangeOf I R f ∧ M.IsSetFunctionFromTo I f D R ∧
      M.IsSetSurjectiveOnto I f D R ∧ M.MemberSubset R B := by
  obtain ⟨R, hr⟩ := ZF.exists_range_of_setFunction hZF I hf.1 hf.2.1
  exact ⟨R, hr, factor hf hr⟩

/-- An internal injection becomes invertible on its image, with both graphs retained. -/
theorem exists_inverse (hZF : M.Models ZF) (hf : M.IsSetInjectionFromTo I f D B) :
    ∃ R inv, M.IsRangeOf I R f ∧ M.MemberSubset R B ∧ M.IsSetBijectionFromTo I f D R ∧
      M.IsSetBijectionFromTo I inv R D ∧
      ∀ y x, M.PairMember I y x inv ↔ M.PairMember I x y f := by
  obtain ⟨R, hr, hmap, honto, hsub⟩ := exists_factor hZF hf.1
  have hb : M.IsSetBijectionFromTo I f D R := ⟨⟨hmap, hf.2⟩, honto⟩
  obtain ⟨inv, hi, he⟩ := ZF.exists_inverseBijectionWithPairs hZF I hb
  exact ⟨R, inv, hr, hsub, hb, hi, he⟩

end PPAC.Migration.SetFunctionRange
