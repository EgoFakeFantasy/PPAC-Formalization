import PPAC.Migration.SmallCardinalBounds
import PPAC.Migration.ForcingGroundFamilyChoice
import PPAC.Migration.ForcingOrdinalDecision
import PPAC.Migration.ConstructionDiagramCoverage
/-! Common support preparation for ordinal choice and uniform maxima in the symmetric model. -/

namespace PPAC.Migration.ForcingUniformMaximum
ppac_model M in_universe u
open Source (Formula)
open ForcingFormula (Force)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingPairUnion (domain domain_semantics)
open ForcingSupportSize (Injection Small)
open ForcingSupportedNames (Supported Range)
open ForcingSupportingRoot (Code)
open ForcingCohenConditions (Condition)
open ForcingConditionGraphs (FunctionOn)
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

/-- Source uniform_maximum_dense roots. The same q and zq are prepared
BEFORE any family member or maximum witness is selected. -/
def Prepared {k : Nat} (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I G F mul w mark : Fin k) (S start d p q Jp Hp Jq Hq zp zq : M.Carrier .set) : Prop :=
  Condition (env (rho 2)) (env w) d ∧ Injection (env (rho 0)) (env I) p ∧ Injection (env (rho 0)) (env I) q ∧
  ForcingDiagramOrder.Sub (env (rho 0)) (env mul) q (env mark) p ∧
  Range (env (rho 0)) p Jp ∧ ForcingLabelPermutations.Fixing (env G) Jp Hp ∧
  Range (env (rho 0)) q Jq ∧ ForcingLabelPermutations.Fixing (env G) Jq Hq ∧
  (∀ pi, (Project.FirstOrderSemantics.reduct M).mem pi Hp → (Project.FirstOrderSemantics.reduct M).mem pi S) ∧
  ForcingLocalRecordPullback.Supported (env (rho 0)) q d ∧ Code zp d p ∧ Code zq d q ∧
  (Project.FirstOrderSemantics.reduct M).mem zp (env (rho 6)) ∧
  (Project.FirstOrderSemantics.reduct M).mem zq (env (rho 6)) ∧
  MapRel (orderFormula (rho 0) mul) env zp start ∧ MapRel (orderFormula (rho 0) mul) env zq start ∧
  ForcingConjugationGraph.Subgroup (env I) (env G) Hq ∧ (Project.FirstOrderSemantics.reduct M).mem Hq (env F)

/-- The EXISTING source support/condition preparation, independent of every
family index, parameter vector, formula and selected witness. -/
model_theorem prepare ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu unit mark I K B G F mul : Fin k) {S start : M.Carrier .set}
    ⟪omegaAndHartogsCardinal⟫
    (hD : Small (env (rho 0)) (env mu))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env unit))
    ⟪coveringPresentation⟫
    (hFilter : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hSF : (Project.FirstOrderSemantics.reduct M).mem S (env F))
    (hStart : (Project.FirstOrderSemantics.reduct M).mem start (env (rho 6))) :
    ∃ d p q Jp Hp Jq Hq zp zq, Prepared env rho I G F mul w mark S start d p q Jp Hp Jq Hq zp zq := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  let R := orderFormula (rho 0) mul
  let W := env (rho 6)
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  have hLarge : ¬ Small (env I) (env mu) := fun h => hI.not_cardinalLessOrEqual (ZF.modelsKP hZF)
    ((ForcingSupportSize.native_small hM _ _).mp h)
  obtain ⟨root,hRoot'⟩ := ConstructionDiagramAmalgamation.whole_embedding hM hMu.1 hI hD
  obtain ⟨d,s,z,hDcond,hS,hZ,hZStart⟩ := ForcingLabelDensity.exists_condition_below hM hPres hm hRoot' hStart
  have hZW := ForcingSupportingRoot.code_mem hPres hDcond hS hZ
  have hZStart' := (orderFormula_semantics env (rho 0) mul z start).mpr hZStart
  obtain ⟨_,J,HJ,hJI,hJSmall,hFixJ,hIncluded⟩ := (hFilter S).mp hSF
  obtain ⟨V,hV,hVI,hVSmall⟩ := ConstructionCohenCompatibility.exists_support hM hw hPres.1 hPres.2.1 hDcond
  have hVSmallMu : Small V (env mu) := by
    obtain ⟨toW,hToW⟩ := (ForcingSupportSize.native_small hM _ _).mp hVSmall
    obtain ⟨omegaToMu,hOmegaToMu⟩ := hMu.2
    exact (ForcingSupportSize.native_small hM _ _).mpr (ZF.exists_compositionInjection hZF pair hToW hOmegaToMu)
  obtain ⟨U,hU⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) J V
  have hUI : (Project.FirstOrderSemantics.reduct M).MemberSubset U (env I) :=
    fun x hx => ((hU x).mp hx).elim (hJI x) (hVI x)
  have hUSmall : Small U (env mu) := SmallCardinalBounds.union hM hw hMu hJSmall hVSmallMu hU
  obtain ⟨p,hp,hPs,hCover⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard
    (hm.2.1 (env mark) hMark) hS hUI hUSmall
  obtain ⟨empty,hEmpty⟩ := ForcingWithTopCarrier.exists_empty hM
  obtain ⟨q,hq,hQp,_⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard
    (hm.2.1 (env mark) hMark) hp (fun x hx => (hEmpty x hx).elim) (ForcingSupportSize.small_empty hM (env mu) hEmpty)
  have hqp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) q p := ⟨env mark,hMark,hQp⟩
  have hps : ForcingDiagramOrder.Le (env (rho 0)) (env mul) p s := ⟨env mark,hMark,hPs⟩
  obtain ⟨Jp,hJp,_,_⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hp hD
  obtain ⟨Hp,hHp⟩ := ForcingLabelPermutations.exists_fixing hM (env G) Jp
  obtain ⟨Jq,hJq,hJqI,hJqSmall⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hq hD
  obtain ⟨Hq,hHq⟩ := ForcingLabelPermutations.exists_fixing hM (env G) Jq
  have hIncludedPS : ∀ pi, (Project.FirstOrderSemantics.reduct M).mem pi Hp →
      (Project.FirstOrderSemantics.reduct M).mem pi S := by
    intro pi hpi
    obtain ⟨hpiG,hpiFix⟩ := (hHp pi).mp hpi
    apply hIncluded pi
    apply (hFixJ pi).mpr
    exact ⟨hpiG,fun x hx => hpiFix x ((hJp x).mpr (hCover x ((hU x).mpr (Or.inl hx))))⟩
  have hDq : ForcingLocalRecordPullback.Supported (env (rho 0)) q d := by
    intro i coordinate bit he
    have hiV := (hV i).mpr ⟨coordinate,bit,he⟩
    exact ConstructionDescentPlacement.range_antitone hqp (hCover i ((hU i).mpr (Or.inr hiV)))
  obtain ⟨zp,hZp⟩ := ForcingSupportingRoot.exists_code hM d p
  obtain ⟨zq,hZq⟩ := ForcingSupportingRoot.exists_code hM d q
  have hZpW := ForcingSupportingRoot.code_mem hPres hDcond hp hZp
  have hZqW := ForcingSupportingRoot.code_mem hPres hDcond hq hZq
  have hZpz := (orderFormula_semantics env (rho 0) mul zp z).mpr
    ((ForcingSupportingRoot.code_le hZp hZ).mpr ⟨fun _ h => h,hps⟩)
  have hZpStart := hpre.2 zp z start hZpW hZW hStart hZpz hZStart'
  have hZqp := (orderFormula_semantics env (rho 0) mul zq zp).mpr
    ((ForcingSupportingRoot.code_le hZq hZp).mpr ⟨fun _ h => h,hqp⟩)
  have hZqStart := hpre.2 zq zp start hZqW hZpW hStart hZqp hZpStart
  have hGroup := ForcingConjugationGraph.fixing_subgroup hM hG hHq hJqI
  have hHqF : (Project.FirstOrderSemantics.reduct M).mem Hq (env F) :=
    (hFilter Hq).mpr ⟨hGroup,Jq,Hq,hJqI,hJqSmall,hHq,fun _ h => h⟩
  exact ⟨d,p,q,Jp,Hp,Jq,Hq,zp,zq,hDcond,hp,hq,hQp,hJp,hHp,hJq,hHq,hIncludedPS,hDq,
    hZp,hZq,hZpW,hZqW,hZpStart,hZqStart,hGroup,hHqF⟩

end PPAC.Migration.ForcingUniformMaximum
