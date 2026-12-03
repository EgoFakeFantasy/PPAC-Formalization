/- Pinned StableSelectors.good_dense:199-206: choose all separating bits,
place them below one strict countable bound, and fill the bounded detector
rows. Reuse existing internal uniformization, Hartogs/regular range bounds,
and the actual Complete extension. Pattern injectivity is the next consumer. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionCohenPairSeparation
import PPAC.Migration.ConstructionSaturationBoundedness

namespace PPAC.Migration.ConstructionGermBoundedRows
ppac_model M in_universe u
open ForcingCohenCoordinates (Cartesian)
open ForcingCohenConditions (Condition)
open ConstructionCohenCompatibility (Entry)
open ConstructionCohenPairSeparation (Pairs Requirement)
open ConstructionGermCosets (Carrier)
open ConstructionGermDetectors (Detectors)
open ConstructionGermDetectorSites (Covers)
open ConstructionGermComplete (Complete)
open ForcingSupportSize (Small)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Bit (lo hi z p b : M.Carrier .set) : Prop := ∃ j k,
  PureKuratowski.Code M z j k ∧ Entry p j b lo ∧ Entry p k b hi

def bit {m : Nat} (lo hi z p b : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.conj (PureKuratowskiProject.code (.bound z.succ.succ) (.bound 1) (.bound 0))
    (.conj (ConstructionCohenCompatibility.entry p.succ.succ 1 b.succ.succ lo.succ.succ)
      (ConstructionCohenCompatibility.entry p.succ.succ 0 b.succ.succ hi.succ.succ))))

interpret_project_formula bit {m} (lo hi z p b) ↔ Bit
  closed_with [PureKuratowskiProject.code, ConstructionCohenCompatibility.entry_freeClosed]
  interpreted_with [KuratowskiZF.code_correct hM, ConstructionCohenCompatibility.entry_semantics hM]

theorem bounded_bits (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w K A p lo hi : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w K)
    (hReg : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) K)
    (hSmall : Small A w) (hReq : ∀ z, (Project.FirstOrderSemantics.reduct M).mem z A → Requirement K lo hi z p) :
    ∃ alpha, (Project.FirstOrderSemantics.reduct M).mem alpha K ∧ Small alpha w ∧
      ∀ z, (Project.FirstOrderSemantics.reduct M).mem z A → Requirement alpha lo hi z p := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let P := KuratowskiZF.interpretation hM
  let schema : Project.BinarySchema 3 := { body := bit 3 4 1 2 0, freeClosed := bit_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases p (Fin.cases lo (fun _ => hi)), free := fun _ => p }
  have he z b : schema.denote env z b ↔ Bit lo hi z p b := bit_semantics hM ((env.push z).push b) 3 4 1 2 0
  obtain ⟨f,hf,hBits⟩ := ExistingSmallUnion.uniformize_formula_l P
    (ConstructionDirectedCardinality.models_zfc hM hChoice) schema env (X := A) (Y := K) (by
      intro z hz
      obtain ⟨j,k,b,hzjk,hb,hlo,hhi⟩ := hReq z hz
      exact ⟨b,hb,(he z b).mpr ⟨j,k,hzjk,hlo,hhi⟩⟩)
  obtain ⟨bound,hbound,hBelow⟩ := ConstructionSaturationBoundedness.countable_bounded hM hw hHartogs hReg hSmall hf
  obtain ⟨alpha,hAlpha,hBoundAlpha⟩ := hReg.isLimitOrdinal.2.2 bound hbound
  have hAlphaOrd := hHartogs.1.mem hAlpha
  have hAlphaSmall := (ForcingSupportSize.native_small hM alpha w).mpr ((hHartogs.2 alpha hAlphaOrd).mp hAlpha)
  refine ⟨alpha,hAlpha,hAlphaSmall,?_⟩
  intro z hz
  obtain ⟨b,_,hzb⟩ := hf.2.2 z hz
  have hbAlpha := (hBelow z b hzb).elim (fun he => he.symm ▸ hBoundAlpha)
    (fun hb => hAlphaOrd.transitive bound hBoundAlpha b hb)
  obtain ⟨j,k,hzjk,hlo,hhi⟩ := (he z b).mp (hBits z b hzb)
  exact ⟨j,k,b,hzjk,hbAlpha,hlo,hhi⟩

/-- The same extending condition has both completely assigned bounded
patterns and separating bits below that one strict bound for every unequal
pair of actual detector sites. No density/choice-of-bits premise remains. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w D I mul q root chain H N X reps det J K C B S lo hi p : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w K)
    (hReg : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) K)
    (hH : Carrier D I mul q root H) (hDet : Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hCovers : Covers w H det J)
    (hJ : Small J w) (hJI : (Project.FirstOrderSemantics.reduct M).MemberSubset J I)
    (hC : Cartesian I K C) (hS : Cartesian C B S)
    (hlo : (Project.FirstOrderSemantics.reduct M).mem lo B) (hhi : (Project.FirstOrderSemantics.reduct M).mem hi B)
    (hp : Condition S w p) :
    ∃ A alpha r, Pairs J A ∧ Small A w ∧ (Project.FirstOrderSemantics.reduct M).mem alpha K ∧ Small alpha w ∧
      Condition S w r ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset p r ∧
        Complete w H N det alpha r ∧ ∀ z, (Project.FirstOrderSemantics.reduct M).mem z A → Requirement alpha lo hi z r := by
  have hNotSmall : ¬ Small K w := fun h => hHartogs.not_cardinalLessOrEqual
    (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) ((ForcingSupportSize.native_small hM K w).mp h)
  obtain ⟨A,r,hPairs,hASmall,hr,hpr,hReq⟩ := ConstructionCohenPairSeparation.construction hM hChoice
    hw hC hS hp hNotSmall hJ hJI hlo hhi
  obtain ⟨alpha,hAlpha,hAlphaSmall,hBounded⟩ := bounded_bits hM hChoice hw hHartogs hReg hASmall hReq
  obtain ⟨W,s,_,_,hs,_,hrs,hComplete⟩ := ConstructionGermComplete.construction hM hw hH hDet hX hCovers
    hJ hJI hAlphaSmall (hHartogs.1.transitive alpha hAlpha) hC hS hlo hr
  exact ⟨A,alpha,s,hPairs,hASmall,hAlpha,hAlphaSmall,hs,fun z hz => hrs z (hpr z hz),hComplete,
    fun z hz => ConstructionCohenPairSeparation.requirement_mono hrs (hBounded z hz)⟩




end PPAC.Migration.ConstructionGermBoundedRows
