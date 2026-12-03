/- Pinned Construction/DiagramPlacements.localized_existential:156-218.
Consume the actual unrestricted-rank witness_placement, existing name support,
diagram coverage and forces_at_supporting_root. No existential/support/density
oracle and no new recursion, choice or forcing backend. -/
import PPAC.Migration.ForcingWitnessPlacement
import PPAC.Migration.ConstructionDiagramCoverage

namespace PPAC.Migration.ForcingLocalizedExistential
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingFormula (Force)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingPairUnion (domain domain_semantics)
open ForcingSupportSize (Injection Small)
open ForcingSupportedNames (Range Supported)
open ForcingSupportingRoot (Code)
open ForcingCohenConditions (Condition)
open ConstructionCohenCompatibility (Restricted Compatible)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
universe u v1 v2
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

private theorem force_reindex {k l n : Nat} (env : Fin k → M.Carrier .set) (other : Fin l → M.Carrier .set)
    (up : Fin k → Fin l) (he : ∀ j, other (up j) = env j) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    (phi : Formula n) (v : Fin n → M.Carrier .set) (p : M.Carrier .set) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) p phi ↔
      Force (orderFormula (up (rho 0)) (up mul)) (domain (fun j => up (rho j)) (up G) (up F))
        other v (env (rho 6)) p phi := by
  apply ForcingSeparation.force_congr ?_ ?_ phi v _ p
  · intro x y
    simp only [orderFormula_semantics,he]
  · intro x
    simp only [domain_semantics,he]

/-- Literal source localized_existential. Every quantified name has arbitrary
internal rank; the one diagram q is specified before choosing the witness.
Both the strengthened condition and its final support lie on that SAME q. -/
theorem localized_existential (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa unit mark H C incoming base I K B G F mul index p q d0 c Jp Hp Jq Hq z0 : Fin k)
    (phi : Formula (n+1)) (v : Fin n → M.Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) (env w) (env mu))
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) (env I) (env mu))
    (hD : Small (env (rho 0)) (env mu))
    (hCard : ConstructionSaturationCardinals.Cardinals hM (env (rho 0)) (env mul) (env mark) (env mu))
    (hMergers : ConstructionSaturationMergers.AllMergers (env w) (env history) (env kappa))
    (hRow : ConstructionTowerHistory.Row (env history) (env kappa) (env (rho 0)) (env mul)
      (env unit) (env mark) (env H) (env C) (env incoming) (env base) (env kappa))
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env unit))
    (hPres : Presentation (env (rho 0)) (env I) (env K) (env B) (env w)
      (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (env I) (env G))
    (hFilter : ForcingSupportFilter.Filter (env I) (env G) (env mu) (env F))
    (hMark : (Project.FirstOrderSemantics.reduct M).mem (env mark) (env (rho 0)))
    (hProbes : ForcingRootProbes.RootProbes (env index) (env (rho 0)) (env mul) (env unit) (env mark))
    (hIndex : ¬ Small (env index) (env w))
    (hp : Injection (env (rho 0)) (env I) (env p)) (hq : Injection (env (rho 0)) (env I) (env q))
    (hSubQ : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) (env q) (env mark) (env p))
    (hJp : Range (env (rho 0)) (env p) (env Jp)) (hHp : ForcingLabelPermutations.Fixing (env G) (env Jp) (env Hp))
    (hJq : Range (env (rho 0)) (env q) (env Jq)) (hHq : ForcingLabelPermutations.Fixing (env G) (env Jq) (env Hq))
    (hv : ∀ j, Supported (fun i => env (rho i)) (env Hp) (v j))
    (_hd0 : Condition (env (rho 2)) (env w) (env d0)) (hc : Condition (env (rho 2)) (env w) (env c))
    (hc0 : (Project.FirstOrderSemantics.reduct M).MemberSubset (env d0) (env c))
    (hcq : ForcingLocalRecordPullback.Supported (env (rho 0)) (env q) (env c))
    (hz0 : Code (env z0) (env d0) (env p))
    (hf : Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) (env z0) (.ex phi)) :
    ∃ a nu out, Condition (env (rho 2)) (env w) a ∧
      (Project.FirstOrderSemantics.reduct M).MemberSubset (env c) a ∧
      ForcingLocalRecordPullback.Supported (env (rho 0)) (env q) a ∧
      ForcingHS.HS actionFormula (fun i => env (rho i)) (env G) (env (rho 6)) (env F) nu ∧
      Supported (fun i => env (rho i)) (env Hq) nu ∧ Code out a (env q) ∧
      Force (orderFormula (rho 0) mul) (domain rho G F) env (Fin.lastCases nu v) (env (rho 6)) out phi := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hLarge : ¬ Small (env I) (env mu) := fun h =>
    hI.not_cardinalLessOrEqual (ZF.modelsKP hZF) ((ForcingSupportSize.native_small hM _ _).mp h)
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  have hqp : ForcingDiagramOrder.Le (env (rho 0)) (env mul) (env q) (env p) := ⟨env mark,hMark,hSubQ⟩
  obtain ⟨cq,hCq⟩ := ForcingSupportingRoot.exists_code hM (env c) (env q)
  have hCqW := ForcingSupportingRoot.code_mem hPres hc hq hCq
  have hCq0 := (orderFormula_semantics env (rho 0) mul cq (env z0)).mpr
    ((ForcingSupportingRoot.code_le hCq hz0).mpr ⟨hc0,hqp⟩)
  obtain ⟨r,hr,hrcq,tau,hTau,hForce⟩ := (ForcingFormula.force_ex _ _ _ _ _ _ _).mp hf cq hCqW hCq0
  have hTauHS := (domain_semantics env rho G F tau).mp hTau
  obtain ⟨dr,r0,zr,hdr,hr0,hZr,hZrr⟩ := ForcingLabelDensity.exists_condition_below hM hPres hm hp hr
  have hZrW := ForcingSupportingRoot.code_mem hPres hdr hr0 hZr
  have hZrr' := (orderFormula_semantics env (rho 0) mul zr r).mpr hZrr
  have hZrcq := hpre.2 zr r cq hZrW hr hCqW hZrr' hrcq
  obtain ⟨hCdr,hR0q⟩ := (ForcingSupportingRoot.code_le hZr hCq).mp
    ((orderFormula_semantics env (rho 0) mul zr cq).mp hZrcq)
  obtain ⟨stabilizer,hStabilizer,hStabilizerF⟩ := ForcingHS.symmetric_of_hs hTauHS
  obtain ⟨_,J,HJ,hJI,hJSmall,hFixJ,hIncluded⟩ := (hFilter stabilizer).mp hStabilizerF
  have hTauSupport : Supported (fun i => env (rho i)) HJ tau := by
    intro pi hpi A hA
    obtain ⟨a,ha,hFixed⟩ := ((hStabilizer pi).mp (hIncluded pi hpi)).2
    have eq := ForcingProductFamily.unique hM ((mapRel_action _ _ _).mp ha) ((mapRel_action _ _ _).mp hA)
    exact eq ▸ hFixed
  obtain ⟨s,hs,hSubS,hCover⟩ := ConstructionDiagramCoverage.extend_through hM hChoice hw hMu hLarge hCard
    (hm.2.1 (env mark) hMark) hr0 hJI hJSmall
  have hSR0 : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s r0 := ⟨env mark,hMark,hSubS⟩
  have hSP := ForcingDiagramPoset.le_trans hm hSR0 (ForcingDiagramPoset.le_trans hm hR0q hqp)
  obtain ⟨Js,hJs,_,_⟩ := ConstructionDescentPlacement.diagram_range hM hMu.1.1 hs hD
  obtain ⟨Hs,hHs⟩ := ForcingLabelPermutations.exists_fixing hM (env G) Js
  have hTauS := ForcingSupportedNames.supported_mono hFixJ hHs (fun x hx => (hJs x).mpr (hCover x hx)) hTauSupport
  have hvS : ∀ j, Supported (fun i => env (rho i)) Hs (v j) := fun j =>
    ForcingSupportedNames.supported_mono hHp hHs
      (fun x hx => (hJs x).mpr (ConstructionDescentPlacement.range_antitone hSP ((hJp x).mp hx))) (hv j)
  have hVecS : ∀ j, Supported (fun i => env (rho i)) Hs (Fin.lastCases tau v j) := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.lastCases_last] using hTauS
    · simpa only [Fin.lastCases_castSucc] using hvS j
  obtain ⟨zs,hZs⟩ := ForcingSupportingRoot.exists_code hM dr s
  have hZsW := ForcingSupportingRoot.code_mem hPres hdr hs hZs
  have hZszr := (orderFormula_semantics env (rho 0) mul zs zr).mpr
    ((ForcingSupportingRoot.code_le hZs hZr).mpr ⟨fun _ h => h,hSR0⟩)
  have hZsr := hpre.2 zs zr r hZsW hZrW hr hZszr hZrr'
  have hForceS := ForcingFormula.mono hM hpre phi _ hr hZsW hZsr hForce
  obtain ⟨dR,hdR,hRestrS,hWithinS⟩ := ConstructionCohenCompatibility.exists_restrict hM hdr Js
  obtain ⟨zR,hZR⟩ := ForcingSupportingRoot.exists_code hM dR s
  have hForceR := ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hPres hG hFilter hs hs (ForcingDiagramPoset.le_refl hm hs)
    hdr hJs hHs hRestrS hZs hZR phi (Fin.lastCases tau v) hVecS hForceS
  obtain ⟨b,hb,hSubP⟩ := hSP
  obtain ⟨delta,_,hRestrP,_⟩ := ConstructionCohenCompatibility.exists_restrict hM hdR (env Jp)
  have hRoot : Compatible (env c) delta := by
    intro x bit bit' hx hx'
    obtain ⟨z,hz,hzc⟩ := hx
    obtain ⟨z',hz',hzDelta⟩ := hx'
    exact hdr.2.1 x bit bit' ⟨z,hz,hCdr z hzc⟩
      ⟨z',hz',((hRestrS z').mp ((hRestrP z').mp hzDelta).1).1⟩
  let other : Fin (k+8) → M.Carrier .set := Fin.cases s (Fin.cases b (Fin.cases dR
    (Fin.cases Js (Fin.cases Hs (Fin.cases delta (Fin.cases tau (Fin.cases zR env)))))))
  let up : Fin k → Fin (k+8) := fun j => j.succ.succ.succ.succ.succ.succ.succ.succ
  have he j : other (up j) = env j := rfl
  have hSupportDR : ForcingLocalRecordPullback.Supported (env (rho 0)) s dR :=
    fun i j bit h => (hJs i).mp (hWithinS i j bit h)
  have hForceR' := (force_reindex env other up he rho G F mul phi (Fin.lastCases tau v) zR).mp hForceR
  obtain ⟨a,nu,out,ha,hca,hNu,hNuSupport,hOut,hForced⟩ := ForcingWitnessPlacement.witness_placement hM hChoice other
    (fun j => up (rho j)) (up I) (up K) (up B) (up w) (up mu) (up G) (up F) (up mul) (up unit) (up mark)
    (up index) (up p) (up q) 0 1 2 (up c) (up Jp) (up Hp) 3 4 (up Jq) (up Hq) 5 6 7 phi v
    hPres hG hNormal hw hMu hLarge hD hm hMark hProbes hIndex hp hq hs hb hSubQ hSubP
    hJp hHp hJs hHs hJq hHq hv hTauHS hTauS hdR hc hSupportDR hRestrP hRoot hZR hForceR'
  have hForced' := (force_reindex env other up he rho G F mul phi (Fin.lastCases nu v) out).mpr hForced
  obtain ⟨aR,haR,hRestrQ,hWithinQ⟩ := ConstructionCohenCompatibility.exists_restrict hM ha (env Jq)
  have hCaR : (Project.FirstOrderSemantics.reduct M).MemberSubset (env c) aR := by
    intro z hz
    obtain ⟨coord,hCoord,bit,hBit,hCode⟩ := (hPres.2.1 z).mp (hc.1 z hz)
    obtain ⟨i,_,j,_,hCoordCode⟩ := (hPres.1 coord).mp hCoord
    have hi := hcq i j bit ⟨coord,hCoordCode,z,hCode,hz⟩
    exact (hRestrQ z).mpr ⟨hca z hz,i,⟨coord,j,bit,hCode,hCoordCode⟩,(hJq i).mpr hi⟩
  have hSupportAR : ForcingLocalRecordPullback.Supported (env (rho 0)) (env q) aR :=
    fun i j bit h => (hJq i).mp (hWithinQ i j bit h)
  have hvQ : ∀ j, Supported (fun i => env (rho i)) (env Hq) (v j) := fun j =>
    ForcingSupportedNames.supported_mono hHp hHq
      (fun x hx => (hJq x).mpr (ConstructionDescentPlacement.range_antitone hqp ((hJp x).mp hx))) (hv j)
  have hVecQ : ∀ j, Supported (fun i => env (rho i)) (env Hq) (Fin.lastCases nu v j) := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [he,Fin.lastCases_last] using hNuSupport
    · simpa only [Fin.lastCases_castSucc] using hvQ j
  obtain ⟨final,hFinal⟩ := ForcingSupportingRoot.exists_code hM aR (env q)
  have hFinalForce := ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hPres hG hFilter hq hq (ForcingDiagramPoset.le_refl hm hq)
    ha hJq hHq hRestrQ hOut hFinal phi (Fin.lastCases nu v) hVecQ hForced'
  exact ⟨aR,nu,final,haR,hCaR,hSupportAR,hNu,hNuSupport,hFinal,hFinalForce⟩

end PPAC.Migration.ForcingLocalizedExistential

