/- Pinned CodeCardinals.ordinalType_lower_count.total:233-253.
Consume actual outside-copy work codes, the EXISTING dense selector and rank
decision. Preserve the SAME copy name through selected-code Links. -/
import PPAC.Migration.ForcingProbeStable
import PPAC.Migration.ForcingGermDensity

namespace PPAC.Migration.ForcingProbeTotal
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCarrier (Code)
open ConstructionComponentCofinal (Chain EncodedArrow EncodedCommon)
open ForcingPrincipalFilter (EqF)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

model_theorem witness_below ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq r a U p e b t Ap Hp XP ordinal enum list J delta zero root vertices chain names Ar Hr codes order ranks selection group : Fin k)
    (theta ntheta : M.Carrier .set)
    (sm m record d tau f z : M.Carrier .set)
    ⟪smallMergerDiagram⟫
    ⟪supportedLabelPresentation⟫
    ⟪stableProbeData⟫
    (hRecord : PureKuratowski.Code M record d tau)
    (hGeom : ForcingClassProfile.Geometry (env (rho 0)) (env mul) (env a) m (env t) (env U))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hzero : ForcingWithTopCarrier.Empty (env zero))
    (hNames : ForcingPowerName.Candidates (fun j => env (rho j)) (env G) (env F) (env bound) (env names))
    (hChain : Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hRoot : Code (env root) (env r) (env a) (env U))
    (hAr : ForcingSupportedNames.Range (env (rho 0)) (env r) (env Ar))
    (hHr : ForcingLabelPermutations.Fixing (env G) (env Ar) (env Hr))
    (hf : (Project.FirstOrderSemantics.reduct M).mem f (env (rho 3)))
    (hdf : ForcingPowerName.Subset d f)
    (hz : ForcingSupportingRoot.Code z f (env r))
    (hCarrier : ForcingTailCodes.Carrier (fun j => env (rho j)) (env G) (env F) (env bound) (env w) (env names) (env chain) (env codes))
    ⟪rankedCohenSelection⟫
    (hIncl : ForcingPowerName.Subset (env Hr) (env group))
    (hChecked : ForcingCheckName.Checked (env top) theta ntheta)
    (hTheta : EqF (orderFormula (rho 0) mul) env (env (rho 6)) f (env r) (env selection) ntheta) :
    ∃ g beta selected rankName nbeta,
      (Project.FirstOrderSemantics.reduct M).mem g (env (rho 3)) ∧
      ForcingPowerName.Subset f g ∧ ForcingPowerName.Subset d g ∧
      ForcingRawRank.Ordinal beta ∧ (Project.FirstOrderSemantics.reduct M).mem beta theta ∧
      (Project.FirstOrderSemantics.reduct M).mem selected (env codes) ∧
      PureKuratowski.PairMember M selected rankName (env ranks) ∧ ForcingCheckName.Checked (env top) beta nbeta ∧
      ForcingCodeSelection.IsSelected env rho I G F mul q bound labels E root w chain codes order selected g ∧
      ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w) (env (rho 0)) (env I) (env mul) (env q) (env chain) g (env root) tau selected ∧
      EqF (orderFormula (rho 0) mul) env (env (rho 6)) g (env r) rankName nbeta := by
  obtain ⟨_,code,hCode,hWorks,hEntries⟩ := ForcingProbeStable.working_at hM hChoice env rho
    w mu history kappa one mark H C incoming base I K B G F mul labelMap top bit labels bound E q Aq Hq r a U p e b t Ap Hp XP ordinal enum list J delta zero root vertices chain names Ar Hr sm m record d tau f z
    hw hMu hI hSmall hMergers hRow hm hp hG hF hLabelMap hTop hLabels hLabelBound hq hAq hHq hE hrI hpI hsmI hAp hHp hXP ha he hmD hb hae hmb hSuba hSubm hSubp hEnum hList hCopy hRecord hGeom hJ hzero hNames hChain hRoot hAr hHr hf hdf hz
  have hLinks : ForcingCodeLinks.Links (orderFormula (rho 0) mul) env (env (rho 6)) (env w)
      (env (rho 0)) (env I) (env mul) (env q) (env chain) f (env root) tau code := by
    have hzW := ForcingConditionGraphs.function_input hChain.1.1 hChain.2.1
    refine ⟨env r,env a,env U,hRoot,env zero,hzW,?_⟩
    intro i hi hzi
    obtain ⟨vertex,hv,_⟩ := hChain.1.1.2 i hi
    obtain ⟨sigma,hs,_⟩ := hCode.1.1.2 i hi
    obtain ⟨n,hn⟩ := hChain.2.2.1 (env zero) i (env root) vertex hzi hChain.2.1 hv
    exact ⟨vertex,sigma,n,hv,hs,hn,hEntries i sigma hs⟩
  obtain ⟨e',he',hfe,selected,hSelected,hSel,hSame⟩ := ForcingGermDensity.existing_dense_selected hM env rho
    I K B w one G F mul q bound labels E root zero vertices chain names codes order
    f code hm hp hw hChain hCarrier hOrder hf ((hCarrier code).mpr hCode) hWorks
  have hSelectedLinks := ForcingCodeLinks.links_same hM env rho mul hm hp hw hChain he' hCode.1
    (ForcingCodeLinks.links_mono hM env rho mul hm hp he' hfe hLinks) hSame
  have hThetaE := ForcingPrincipalFilter.eqF_mono hM env rho mul hm hp he' hrI hfe hTheta
  obtain ⟨ze,hze,hTypeEq⟩ := hThetaE
  obtain ⟨rankName,hRankName,_⟩ := hRanks.1.2 selected hSelected
  have hRa := (ForcingCodeSelection.mapRel_relation hM env rho I G F mul q bound labels E root w chain codes order selected e').mpr hSel
  obtain ⟨g,zg,beta,nbeta,hg,heg,hzg,hBeta,hBetaTheta,hNbeta,hRankEq⟩ :=
    ForcingCohenRankConsumers.rank_decide hM hChoice env rho G F mul I w
      (ForcingCodeSelection.relation rho I G F mul q bound labels E root w chain codes order) id
      hw hMu hI hSmall hMergers hRow hm hp hG hF hrI hAr hHr hTop hOrder hRanks hSelection hFamily hIncl
      ((hp.2.2.1 e').mp he') hze hSelected hRankName hRa hChecked hTypeEq
  have hgP := (hp.2.2.1 g).mpr hg
  exact ⟨g,beta,selected,rankName,nbeta,hgP,(fun x hx => heg x (hfe x hx)),
    (fun x hx => heg x (hfe x (hdf x hx))),hBeta,hBetaTheta,hSelected,hRankName,hNbeta,
    ForcingCodeSelection.isSelected_mono heg hSel,
    ForcingCodeLinks.links_mono hM env rho mul hm hp hgP heg hSelectedLinks,⟨zg,hzg,hRankEq⟩⟩



end PPAC.Migration.ForcingProbeTotal
