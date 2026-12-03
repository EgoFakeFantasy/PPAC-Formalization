/- Pinned ClassFibers.localListOrdinal/localListEquiv/localList/mem_localList.
Enumerate the entire existing internal LocalName carrier by an internal ordinal;
collect every entry with the actual condition set. No replacement name universe. -/
import PPAC.Migration.ForcingLocalNames
import PPAC.Migration.ForcingOrdinalFixed
import PPAC.Migration.ConstructionConcreteCardinals
import PPAC.Migration.ConstructionDescentPlacement
import PPAC.Migration.ConstructibleSource

namespace PPAC.Migration.ForcingLocalList
ppac_model M in_universe u
open Source (Formula)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces)
open ForcingPowerName (trueTest)
set_option maxRecDepth 8192

theorem construct (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (v : Fin 7 → M.Carrier .set) {I K B w mu G F bound r A H : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hp : ForcingProductFamily.Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingSupportFilter.Filter I G mu F)
    (hr : ForcingSupportSize.Injection (v 0) I r) (hSmall : ForcingSupportSize.Small (v 0) mu)
    (hRange : ForcingSupportedNames.Range (v 0) r A) (hFix : ForcingLabelPermutations.Fixing G A H) :
    ∃ X ordinal enum list,
      ForcingLocalNames.Carrier v G F bound H X ∧
      (Project.FirstOrderSemantics.reduct M).IsOrdinal ordinal ∧
      (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) enum ordinal X ∧
      ForcingCollectedName.Collected trueTest Fin.elim0 ordinal enum (v 6) list ∧
      ForcingOrdinalFixed.Fixed v G F H list := by
  obtain ⟨A',hA',hAI,hASmall⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hr hSmall
  have hAA := ForcingCohenOrderAction.image_unique hM hRange hA'
  subst A'
  have hGroup := ForcingConjugationGraph.fixing_subgroup hM hG hFix hAI
  have hHF := (hF H).mpr ⟨hGroup,A,H,hAI,hASmall,hFix,fun _ h => h⟩
  obtain ⟨X,hX⟩ := ForcingLocalNames.exists_carrier hM v G F bound H
  obtain ⟨ordinal,hCard,hEnum⟩ := ConstructionConcreteCardinals.cardinal_of_set hM hChoice X
  obtain ⟨enum,hEnum⟩ := hEnum
  obtain ⟨list,hList⟩ := ForcingCollectedName.exists_collected hM trueTest Fin.elim0 ordinal enum (v 6)
  have hFamily : ForcingOrdinalFixed.FixedFamily v G F H ordinal enum := by
    intro i hi name hin
    have hn := (hX name).mp (hEnum.1.1.output_mem_of_pairMember hin)
    exact ⟨hn.1.1,hn.2⟩
  have hInvariant : ForcingOrdinalFixed.Invariant trueTest Fin.elim0 v H ordinal :=
    fun _ _ _ _ _ _ _ _ _ _ _ => fun h => h
  exact ⟨X,ordinal,enum,list,hX,hCard.1,hEnum,hList,
    ForcingOrdinalFixed.collected_fixed hM trueTest Fin.elim0 v hp hG
      (ForcingNormalFilter.is_normal hM hw hMu hG hF) hGroup hHF hFamily hInvariant hList⟩

/-- The SAME enumerated list includes exactly the dense local-name values. -/
theorem mem_localList (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (R : Formula (k+2)) (env : Fin k → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    {G F bound H X ordinal enum list nu p : M.Carrier .set}
    (hpre : ForcingAtomicBasic.PreorderOn R env (v 6))
    (hX : ForcingLocalNames.Carrier v G F bound H X)
    (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) enum ordinal X)
    (hList : ForcingCollectedName.Collected trueTest Fin.elim0 ordinal enum (v 6) list)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p (v 6)) :
    Forces false R env (v 6) nu list p ↔
      ∀ q, (Project.FirstOrderSemantics.reduct M).mem q (v 6) → MapRel R env q p →
        ∃ s, (Project.FirstOrderSemantics.reduct M).mem s (v 6) ∧ MapRel R env s q ∧
          ∃ name, ForcingLocalNames.LocalName v G F bound H name ∧ Forces true R env (v 6) nu name s := by
  rw [ForcingAtomicRelations.mem_iff hM]
  constructor
  · intro h q hq hqp
    obtain ⟨s,name,t,hs,hsq,_,he,_,hEq⟩ := h.2 q hq hqp
    obtain ⟨_,i,_,hin,_⟩ := (ForcingCollectedName.edge_collected hM hList name t).mp he
    exact ⟨s,hs,hsq,name,(hX name).mp (hEnum.1.1.output_mem_of_pairMember hin),hEq⟩
  · intro h
    refine ⟨hp,fun q hq hqp => ?_⟩
    obtain ⟨s,hs,hsq,name,hn,hEq⟩ := h q hq hqp
    obtain ⟨i,hi,hin⟩ := hEnum.2 name ((hX name).mpr hn)
    exact ⟨s,name,s,hs,hsq,hs,(ForcingCollectedName.edge_collected hM hList name s).mpr
      ⟨hs,i,hi,hin,fun h => h⟩,hpre.1 s hs,hEq⟩

theorem localName_mem_localList (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (R : Formula (k+2)) (env : Fin k → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    {G F bound H X ordinal enum list nu p : M.Carrier .set}
    (hpre : ForcingAtomicBasic.PreorderOn R env (v 6))
    (hX : ForcingLocalNames.Carrier v G F bound H X)
    (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) enum ordinal X)
    (hList : ForcingCollectedName.Collected trueTest Fin.elim0 ordinal enum (v 6) list)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p (v 6))
    (hNu : ForcingLocalNames.LocalName v G F bound H nu) : Forces false R env (v 6) nu list p :=
  (mem_localList hM R env v hpre hX hEnum hList hp).mpr
    (fun q hq _ => ⟨q,hq,hpre.1 q hq,nu,hNu,ForcingAtomicBasic.eq_refl hM hpre nu q hq⟩)

end PPAC.Migration.ForcingLocalList
