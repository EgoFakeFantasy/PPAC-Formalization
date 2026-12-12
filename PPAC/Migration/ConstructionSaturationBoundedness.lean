/- Pinned CompleteRounds.RoundOrdinal.countable_bounded:496.
All subsets and maps are internal set codes, including internally countable
sets in nonstandard models. Reuse native bounded/cofinal dichotomy and the
membership wellorder type; no new cardinal, choice or recursion backend. -/
import PPAC.Migration.ConstructionSaturationIndex

namespace PPAC.Migration.ConstructionSaturationBoundedness
ppac_model M in_universe u
open ForcingSupportSize (Small)
set_option maxRecDepth 8192

/-- A cofinal subset of a regular cardinal cannot inject into a set which
does not admit an injection from the cardinal. -/
theorem bounded_of_no_injection (hM : FirstOrder.Theory.Models M nativeZF)
    {w kappa A : M.Carrier .set}
    (hRegular : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa)
    (hNo : ¬ (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) kappa w)
    (hSmall : (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual (KuratowskiZF.interpretation hM) A w)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset A kappa) :
    (Project.FirstOrderSemantics.reduct M).IsBoundedSubsetOfOrdinal A kappa := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  rcases Structure.bounded_or_cofinalSubset hZF hRegular.isLimitOrdinal hSub with hBounded | hCofinal
  · exact hBounded
  · apply False.elim
    obtain ⟨relation,orderType,hRelation,hOrder,hType⟩ :=
      ZF.exists_membershipWellOrderType_of_subsetOrdinal hZF I hRegular.isCardinal.1 hSub
    have hOrdinal := hType.isOrdinal hZF I hOrder
    obtain ⟨toA,hToA⟩ := (hType.equinumerous hZF I hOrder).symm hZF I
    obtain ⟨toW,hToW⟩ := hSmall
    obtain ⟨typeToW,hTypeToW⟩ := ZF.exists_compositionInjection hZF I hToA.1 hToW
    rcases hCofinal.cofinality_le_orderType hZF I hRelation hOrder hType hRegular with he | hlt
    · subst orderType
      exact hNo ⟨typeToW,hTypeToW⟩
    · obtain ⟨inclusion,hInclusion⟩ := ZF.exists_inclusionInjection hZF I (hOrdinal.transitive kappa hlt)
      exact hNo
        (ZF.exists_compositionInjection hZF I hInclusion hTypeToW)

theorem countable_subset_bounded (hM : FirstOrder.Theory.Models M nativeZF)
    {w kappa A : M.Carrier .set}
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w kappa)
    (hRegular : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa)
    (hSmall : Small A w)
    (hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset A kappa) :
    (Project.FirstOrderSemantics.reduct M).IsBoundedSubsetOfOrdinal A kappa := by
  exact bounded_of_no_injection hM hRegular (hHartogs.not_cardinalLessOrEqual
    (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))) ((ForcingSupportSize.native_small hM A w).mp hSmall) hSub

theorem countable_range_bounded (hM : FirstOrder.Theory.Models M nativeZF)
    {w kappa A f range : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w kappa)
    (hRegular : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa)
    (hSmall : Small A w)
    (hFunction : (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) f A kappa)
    (hRange : (Project.FirstOrderSemantics.reduct M).IsRangeOf (KuratowskiZF.interpretation hM) range f) :
    (Project.FirstOrderSemantics.reduct M).IsBoundedSubsetOfOrdinal range kappa := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨hSub,hRangeSmall⟩ := ExistingOrdinalImage.range_bound I hZF (hw.isOrdinal hZF)
    ((ForcingSupportSize.native_small hM A w).mp hSmall) hFunction hRange
  exact countable_subset_bounded hM hHartogs hRegular
    ((ForcingSupportSize.native_small hM range w).mpr hRangeSmall) hSub


/-- The exact source consumer: an actual internal bound for every internal
function with countable domain. The range is constructed, never a premise. -/
theorem countable_bounded (hM : FirstOrder.Theory.Models M nativeZF)
    {w kappa A f : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w kappa)
    (hRegular : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa)
    (hSmall : Small A w)
    (hFunction : (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) f A kappa) :
    ∃ j, (Project.FirstOrderSemantics.reduct M).mem j kappa ∧
      ∀ a b, (Project.FirstOrderSemantics.reduct M).PairMember (KuratowskiZF.interpretation hM) a b f →
        b = j ∨ (Project.FirstOrderSemantics.reduct M).mem b j := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨range,hRange⟩ := ZF.exists_range_of_setFunction hZF (KuratowskiZF.interpretation hM)
    hFunction.1 hFunction.2.1
  obtain ⟨j,hj,hBound⟩ := (countable_range_bounded hM hw hHartogs hRegular hSmall hFunction hRange).exists_bound
  exact ⟨j,hj,fun a b hab => hBound b ((hRange b).mpr ⟨a,hab⟩)⟩


end PPAC.Migration.ConstructionSaturationBoundedness
