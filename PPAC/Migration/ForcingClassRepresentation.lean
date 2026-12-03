/- Pinned AvailableRecords.classRepresentationSet_denseBelow:125-156.
All stronger Cohen conditions, actual diagram order, support coverage and the
specified label in the SAME diagram are retained. Consume the preceding
label-class density and the source extend_through; no generic filter oracle. -/
import PPAC.Migration.ForcingLabelDensity
import PPAC.Migration.ConstructionDiagramCoverage

namespace PPAC.Migration.ForcingClassRepresentation
ppac_model M in_universe u
open ForcingProductFamily (Presentation actionFormula)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
open ForcingSupportingRoot (Code code_mem)
open ForcingSupportSize (Injection Small)
open ForcingPowerName (Subset)
open ForcingPairUnion (domain)
open ConstructionDiagramCoverage (Covers)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem denseBelow (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {I K B w mu e mark root c t b labels E tau d0 z0 : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hLarge : ¬ Small I mu)
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) mark mu)
    (hmark : (Project.FirstOrderSemantics.reduct M).mem mark (env (rho 0)))
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hroot : Injection (env (rho 0)) I root)
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hc : ForcingConditionGraphs.FunctionOn K c) (ht : ForcingWithTopCarrier.Empty t)
    (hA : ForcingLabelSet.LabelSet (env (rho 6)) I K c t b labels)
    (hE : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) E)
    (hTau : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) tau)
    (hd0 : ForcingCohenConditions.Condition (env (rho 2)) w d0) (hz0 : Code z0 d0 root)
    (hf : ForcingFormula.Force (orderFormula (rho 0) mul) (domain rho G F) env
      (Source.SetLanguage.args3 tau labels E) (env (rho 6)) z0 (ForcingEligibility.isClass 0 1 2)) :
    ∀ d, ForcingCohenConditions.Condition (env (rho 2)) w d → Subset d0 d →
      ∃ a r H j x name z, ForcingCohenConditions.Condition (env (rho 2)) w a ∧ Subset d a ∧
        Injection (env (rho 0)) I r ∧ ForcingDiagramOrder.Le (env (rho 0)) (env mul) r root ∧
        ConstructionCohenCompatibility.Support a H ∧ Covers (env (rho 0)) H r ∧
        (Project.FirstOrderSemantics.reduct M).mem j I ∧ ConstructionPlacementTriple.ImageAt r (env (rho 0)) j ∧
        ForcingLabelNames.Label (env (rho 6)) K c t j b x ∧
        ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) name ∧
        ForcingRelationClass.Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) labels E x name ∧
        Code z a r ∧ Forces true (orderFormula (rho 0) mul) env (env (rho 6)) tau name z := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have hz0W := code_mem hpres hd0 hroot hz0
  intro d hd hdd
  obtain ⟨zd,hzd⟩ := ForcingSupportingRoot.exists_code hM d root
  have hzdW := code_mem hpres hd hroot hzd
  have hzd0 := (orderFormula_semantics env (rho 0) mul zd z0).mpr
    ((ForcingSupportingRoot.code_le hzd hz0).mpr ⟨hdd,ForcingDiagramPoset.le_refl hm hroot⟩)
  obtain ⟨z,a,s,j,x,name,hzW,hzzd,ha,hs,hzas,hj,hx,hn,hClass,heq⟩ :=
    ForcingLabelDensity.class_label_dense hM env rho G F mul hw hMu hpres hm hroot hG hF hc ht hA hE hTau hz0W hf
      zd hzdW hzd0
  obtain ⟨hda,hsroot⟩ := (ForcingSupportingRoot.code_le hzas hzd).mp
    ((orderFormula_semantics env (rho 0) mul z zd).mp hzzd)
  obtain ⟨H,hH,hHI,hHw⟩ := ConstructionCohenCompatibility.exists_support hM hw hpres.1 hpres.2.1 ha
  obtain ⟨hToW,hhToW⟩ := (ForcingSupportSize.native_small hM H w).mp hHw
  obtain ⟨wToMu,hwToMu⟩ := hMu.2
  have hHmu : Small H mu := (ForcingSupportSize.native_small hM H mu).mpr
    (ZF.exists_compositionInjection hZF pair hhToW hwToMu)
  have hwmu : Small w mu := (ForcingSupportSize.native_small hM w mu).mpr hMu.2
  obtain ⟨single,hSingle⟩ := ForcingWithTopCarrier.exists_single hM j
  obtain ⟨J,hJ⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) H single
  have hJI : Subset J I := by
    intro y hy
    rcases (hJ y).mp hy with hy | hy
    · exact hHI y hy
    · exact ((hSingle y).mp hy).symm ▸ hj
  have hJmu := ForcingSupportIntersection.small_union hM hw hMu hHmu
    (ForcingLabelNames.singleton_small hM hw hwmu hSingle) hJ
  obtain ⟨r,hr,hSub,hCover⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard
    (hm.2.1 mark hmark) hs hJI hJmu
  have hrs : ForcingDiagramOrder.Le (env (rho 0)) (env mul) r s := ⟨mark,hmark,hSub⟩
  obtain ⟨zr,hzr⟩ := ForcingSupportingRoot.exists_code hM a r
  have hzrW := code_mem hpres ha hr hzr
  have hzrLe := (orderFormula_semantics env (rho 0) mul zr z).mpr
    ((ForcingSupportingRoot.code_le hzr hzas).mpr ⟨fun _ hy => hy,hrs⟩)
  exact ⟨a,r,H,j,x,name,zr,ha,hda,hr,ForcingDiagramPoset.le_trans hm hrs hsroot,hH,
    fun y hy => hCover y ((hJ y).mpr (Or.inl hy)),hj,
    hCover j ((hJ j).mpr (Or.inr ((hSingle j).mpr rfl))),hx,hn,hClass,hzr,
    ForcingAtomicBasic.eq_mono hM hpre hzrW hzrLe heq⟩

end PPAC.Migration.ForcingClassRepresentation
