/- Fixed AssignedGraphs.graphRelation_inj:136-155. Both actual orbit records
and label vertices are instantiated before calling existing compatible_inj.
No uncountability or injective ground-coding assumption is added. -/
import PPAC.Migration.ForcingAssignedRecordCompatibility
import PPAC.Migration.ForcingLabelDensity

namespace PPAC.Migration.ForcingAssignedGraphInj
ppac_model M in_universe u
open ForcingAssigned (Assigned Fields Functions Germs)
open ForcingSupportSize (MapsTo Injection)
open ForcingComponentFibers (VertexFiber)
open ForcingMapConditions (MapRel)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingAtomicRelations (Forces)
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-- Fixed AssignedGraphs.graphRelation_inj:136-155; actual common outputs force equal inputs. -/
model_theorem holds_inj ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫ (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records : Fin k) (families : Fin 16 → Fin k)
    {p x y z : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal (env K))
    ⟪diagramActionAndFilter⟫
    ⟪omegaAndHartogsCardinal⟫
    ⟪smallDiagramAndOmega⟫
    ⟪mergersAndRows⟫
    ⟪boundedLabels⟫
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    ⟪supportedRange⟫
    ⟪assignmentGraphDiagrams⟫
    (h : ForcingAssignedGraph.Holds hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p x z)
    (h' : ForcingAssignedGraph.Holds hM env rho I G F mul q bound labels E w top K B zero Q labelMap bit families p y z) :
    Forces true (orderFormula (rho 0) mul) env (env (rho 6)) x y p := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  apply ForcingAtomicBasic.eq_of_dense hM hpre h.1
  intro r hr hrp
  obtain ⟨s,hsr,d,v,j,tau,r1,i1,U1,c1,n1,hd,hcv,hv,hj,hEntry,hc1,hsc1,ha,hn1,hxj,hyt⟩ := h.2 r hr hrp
  have hs := ForcingAtomicBasic.condition hM hxj
  obtain ⟨t,hts,e,v2,j2,sigma,r2,i2,U2,c2,n2,he,hcv2,hv2,hj2,hEntry2,hc2,htc2,hb,hn2,hxj2,hzs⟩ := h'.2 s hs (hpre.2 s r p hs hr h.1 hsr hrp)
  have ht := ForcingAtomicBasic.condition hM hxj2
  obtain ⟨f,commonRoot,c,hf,hRoot,hc,hct⟩ := ForcingLabelDensity.exists_condition_below hM hp hm hq ht
  have hcW := ForcingSupportingRoot.code_mem hp hf hRoot hc
  have hct' := (orderFormula_semantics env (rho 0) mul c t).mpr hct
  have hcs := hpre.2 c t s hcW ht hs hct' hts
  have hc1W := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 d).mp hd) hv.1 hc1
  have hc2W := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 e).mp he) hv2.1 hc2
  have hb1 := (ForcingSupportingRoot.code_le hc hc1).mp ((orderFormula_semantics env (rho 0) mul c c1).mp (hpre.2 c s c1 hcW hs hc1W hcs hsc1))
  have hb2 := (ForcingSupportingRoot.code_le hc hc2).mp ((orderFormula_semantics env (rho 0) mul c c2).mp (hpre.2 c t c2 hcW ht hc2W hct' htc2))
  have hValueEq := ForcingAtomicLaws.eq_trans hM hpre (ForcingAtomicBasic.eq_symm hM (ForcingAtomicBasic.eq_mono hM hpre hcW hcs hyt)) (ForcingAtomicBasic.eq_mono hM hpre hcW hct' hzs)
  have hjEq := (ForcingAssignedRecordCompatibility.compatible_from_records hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound zero vertices names diagrams objImage objects maps Q pr arrows mapImage high records families d v j tau e v2 sigma f commonRoot r1 i1 U1 r2 i2 U2 j2
    hK hm hJ hp hG hF hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hq hRange hHq hE hDiagrams hObj hObjects hCommon hVertices hQuotient hProjection hReps hChains ((hp.2.2.1 f).mpr hf) hb1.1 ha hArrows hMaps hMapFamily hcv hv hb1.2 hb2.1 hb hcv2 hv2 hb2.2 hRecords hProjections hRoot hEntry2).2 hEntry ⟨c,hc,hValueEq⟩
  subst j2
  have hnEq := ForcingLabelNames.unique hM hn1 hn2
  subst n2
  exact ⟨c,hcW,hpre.2 c s r hcW hs hr hcs hsr,
    ForcingAtomicLaws.eq_trans hM hpre (ForcingAtomicBasic.eq_mono hM hpre hcW hcs hxj)
      (ForcingAtomicBasic.eq_symm hM (ForcingAtomicBasic.eq_mono hM hpre hcW hct' hxj2))⟩

end PPAC.Migration.ForcingAssignedGraphInj
