/- Pinned QuotientTransport.LocalName.transportEquiv:52-61, consuming
LocalQuotients.LocalName/transport. Reuse existing bound stability, HS action,
fixing-subgroup conjugacy and name inverse. No alternate name carrier. -/
import PPAC.Migration.ForcingLocalTransport

namespace PPAC.Migration.ForcingLocalNameTransport
ppac_model M in_universe u
open Source (Formula)
open Source.SetLanguage (args2)
open ForcingSupportSize (Injection)
open ForcingStabilizerTransport (Image)
open ForcingProductCovariance (SystemData)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingStabilizer (Action)
open ForcingSupportedNames (Supported)
open ForcingLocalNames (LocalName Carrier)
open ForcingPowerName (Bound Subset)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem bound_supported (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {I K B w G F labels bound : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G)
    (hHS : ForcingHS.HS actionFormula v G (v 6) F labels) (hFix : Supported v G labels)
    (hBound : Bound (v 6) labels bound) : Supported v G bound := by
  obtain ⟨S,b,hS,_,_,hb,hStable⟩ := ForcingPowerName.exists_bound hM v hp hG hHS
  have he : b = bound := (ModelTransfer.extensionality hM).eq_of_same_members b bound
    (fun z => (hb z).trans (hBound z).symm)
  subst b
  intro pi hpi a ha
  exact hStable pi ((hS pi).mpr ⟨hpi,a,ha,hFix pi hpi a ha⟩) a ha

theorem reverse_data (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {I K B w G F mu pi inv c a ai : M.Carrier .set}
    (h : SystemData v I K B w G F mu pi inv c a ai) :
    ∃ d, SystemData v I K B w G F mu inv pi d ai a := by
  obtain ⟨hp,hG,hpi,hinv,hpii,_,_,ha,hai,hF⟩ := h
  have hi : ForcingConditionGraphs.InverseGraph inv pi := fun x y => (hpii y x).symm
  obtain ⟨d,hd,hdg⟩ := ForcingConjugationGraph.exists_graph hM hG hinv hpi hi
  exact ⟨d,hp,hG,hinv,hpi,hi,hd,hdg,hai,ha,hF⟩

theorem local_name_move (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {I K B w G F mu pi inv c a ai bound J JT H HT nu out : M.Carrier .set}
    (hData : SystemData v I K B w G F mu pi inv c a ai)
    (hBound : Supported v G bound) (hJ : Subset J I) (hImage : Image pi J JT)
    (hH : ForcingLabelPermutations.Fixing G J H) (hHT : ForcingLabelPermutations.Fixing G JT HT)
    (hn : LocalName v G F bound H nu) (hAct : Action (v 6) a nu out) : LocalName v G F bound HT out := by
  have hc := ForcingProductCovariance.context_of_data hM hData
  obtain ⟨hp,hG,hpi,hinv,hpii,hcPerm,hcg,ha,_,_⟩ := hData
  have hFixImage := ForcingConjugationGraph.fixing_image hG hpi hinv.1 hpii hcPerm hcg hImage hJ hH hHT
  have hb := hBound pi ((hG pi).mpr hpi) a ((mapRel_action v pi a).mpr ha)
  refine ⟨⟨ForcingHSAction.hs_action hM hc nu hn.1.1 out hAct,
    ForcingPowerName.map_subset hM hc.2.2.1.1 hn.1.2 hAct hb⟩,?_⟩
  intro t ht actT hat
  obtain ⟨s,hs,hst⟩ := (hFixImage t).mp ht
  have hsG := ((hH s).mp hs).1
  have htG := ((hHT t).mp ht).1
  obtain ⟨actS,has⟩ := hc.1.1 s hsG
  have hFixed : ForcingStabilizer.Fixed actionFormula v (v 6) nu s := ⟨actS,has,hn.2 s hs actS has⟩
  obtain ⟨bt,hbt,hfix⟩ := (ForcingStabilizerTransport.fixed_transport hM hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
    hc.2.2.2.2.2.1 hsG htG hst (ForcingHS.isName hn.1.1) hAct).mp hFixed
  have he := ForcingProductFamily.unique hM ((mapRel_action v t bt).mp hbt) ((mapRel_action v t actT).mp hat)
  subst bt
  exact hfix

/-- The graph of the literal raw name action, restricted to the actual source carrier. -/
def Graph (W a X f : M.Carrier .set) : Prop := ∀ nu out,
  PureKuratowski.PairMember M nu out f ↔ (Project.FirstOrderSemantics.reduct M).mem nu X ∧ Action W a nu out

theorem exists_graph (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {I K B w G F mu pi inv c a ai bound J JT H HT X Y : M.Carrier .set}
    (hData : SystemData v I K B w G F mu pi inv c a ai)
    (hBound : Supported v G bound) (hJ : Subset J I) (hImage : Image pi J JT)
    (hH : ForcingLabelPermutations.Fixing G J H) (hHT : ForcingLabelPermutations.Fixing G JT HT)
    (hX : Carrier v G F bound H X) (hY : Carrier v G F bound HT Y) :
    ∃ f, Injection X Y f ∧ Graph (v 6) a X f ∧
      ∀ out, (Project.FirstOrderSemantics.reduct M).mem out Y →
        ∃ nu, (Project.FirstOrderSemantics.reduct M).mem nu X ∧ PureKuratowski.PairMember M nu out f := by
  have hc := ForcingProductCovariance.context_of_data hM hData
  let params := args2 (v 6) a
  let query : Formula 4 := ForcingStabilizer.action 0 1 2 3
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 := {
    bound := fun j => params j.rev, free := fun _ => X }
  have he nu out : (ProjectSyntax.binary query).denote env nu out ↔ Action (v 6) a nu out := by
    rw [ForcingMapConditions.binary_semantics hM query params X nu out]
    simp only [ForcingMapConditions.MapRel,query,ForcingStabilizer.action_semantics (M := M)]
    rfl
  obtain ⟨f,hf,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) (ProjectSyntax.binary query) env (source := X) (target := Y)
    (fun nu _ => by
      obtain ⟨out,hout⟩ := ForcingNameConjugacy.exists_action hM hc.2.2.1.1 nu
      exact ⟨out,(he nu out).mpr hout⟩)
    (fun nu _ x y hx hy => ForcingNameConjugacy.unique hM hc.2.2.1.1 ((he nu x).mp hx) ((he nu y).mp hy))
    (fun nu out hnu hout => (hY out).mpr (local_name_move hM hData hBound hJ hImage hH hHT ((hX nu).mp hnu) ((he nu out).mp hout)))
  have hGraph : Graph (v 6) a X f := fun nu out => (hEdge nu out).trans (and_congr Iff.rfl (he nu out))
  refine ⟨f,⟨(ForcingSupportSize.native_mapsTo hM X Y f).mpr hf,?_⟩,hGraph,?_⟩
  · intro x y z hx hy
    obtain ⟨hx,hxz⟩ := (hGraph x z).mp hx
    obtain ⟨hy,hyz⟩ := (hGraph y z).mp hy
    exact ForcingNameConjugacy.injective hM hc.2.2.1 (ForcingHS.isName ((hX x).mp hx).1.1)
      (ForcingHS.isName ((hX y).mp hy).1.1) hxz hyz
  · intro out hout
    obtain ⟨d,hReverse⟩ := reverse_data hM hData
    have hRC := ForcingProductCovariance.context_of_data hM hReverse
    obtain ⟨nu,hnu⟩ := ForcingNameConjugacy.exists_action hM hRC.2.2.1.1 out
    have hpi := hData.2.2.1
    have hJT : Subset JT I := by
      intro t ht
      obtain ⟨s,_,hst⟩ := (hImage t).mp ht
      exact hpi.1.2 s t hst
    have hInvImage := ForcingCohenOrderAction.reverse_image hpi hData.2.2.2.2.1 hJ hImage
    have hnuLocal := local_name_move hM hReverse hBound hJT hInvImage hHT hH ((hY out).mp hout) hnu
    have hBack := ForcingNameConjugacy.inverse_action hM hRC.2.2.1.1 hc.2.2.1.1
      (fun x y => (hc.2.2.2.2.1 y x).symm) (ForcingHS.isName ((hY out).mp hout).1.1) hnu
    exact ⟨nu,(hX nu).mpr hnuLocal,(hGraph nu out).mpr ⟨(hX nu).mpr hnuLocal,hBack⟩⟩


theorem range_image {D pi r R J JT : M.Carrier .set} (hJ : ForcingSupportedNames.Range D r J)
    (hComp : ForcingConditionGraphs.CompositionGraph D pi r R) (hImage : Image pi J JT) :
    ForcingSupportedNames.Range D R JT := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := (hImage y).mp hy
    obtain ⟨k,hk,hkx⟩ := (hJ x).mp hx
    exact ⟨k,hk,(hComp k y).mpr ⟨hk,x,hkx,hxy⟩⟩
  · rintro ⟨k,hk,hky⟩
    obtain ⟨_,x,hkx,hxy⟩ := (hComp k y).mp hky
    exact (hImage y).mpr ⟨x,(hJ x).mpr ⟨k,hk,hkx⟩,hxy⟩

end PPAC.Migration.ForcingLocalNameTransport
