/- Pinned QuotientActions.Chain.tailFixer_fixes_label:327 and
StableSelectors.preliminaryPoint_move:392. Labels are actual raw label indices.
Reuse the existing common fibers and Preliminary covariance; no new quotient,
action, choice or completeness backend. Consumer: Corrected representative
independence under the simultaneous action on all four assignment coordinates. -/
import PPAC.Migration.ForcingGermCovariance
import PPAC.Migration.ForcingConcreteLabels

namespace PPAC.Migration.ForcingAssignmentCovariance
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingComponentFibers (VertexFiber)
open ForcingGermPreliminary (Preliminary preliminary)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- The actual tail permutation fixes every member of the root label fiber. -/
theorem tail_fixes_label (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain diagrams objImage objects maps labelSet pi label : M.Carrier .set}
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hCommon : ForcingConcreteLabels.CommonFibers D I mul objects maps)
    (hRootFiber : VertexFiber D mul objects maps root labelSet)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hTail : ForcingTailCovariance.TailFixes w D pi chain)
    (hLabel : (Project.FirstOrderSemantics.reduct M).mem label labelSet) :
    PureKuratowski.PairMember M label label pi := by
  obtain ⟨N,vertex,r,a,U,A,_,hNv,hCode,hA,hFix⟩ := hTail
  have hRelated := hChain.2.2.2.1 N vertex hNv
  have hv : ConstructionComponentCarrier.EncodedVertex D I mul q vertex := by
    obtain ⟨s,b,V,t,c,W,_,ht,_,hVertex,_⟩ := hRelated
    exact ⟨t,c,W,ht,hVertex⟩
  obtain ⟨X,hX⟩ := ForcingComponentFibers.exists_vertexFiber hM hDiagrams hObj hv
  have hEqual := hCommon q root vertex labelSet X hRelated hRootFiber hX
  have hx : (Project.FirstOrderSemantics.reduct M).mem label X := hEqual ▸ hLabel
  obtain ⟨r',a',U',Or,hCode',hr,hFiber⟩ := hX
  obtain ⟨er,ea,eU⟩ := ConstructionComponentCarrier.code_injective hCode hCode'
  subst r'
  have hOr := ((hObjects r Or).mp hr).2
  have eA := ForcingLabelSystem.range_unique hM hA hOr
  exact hFix label (eA.symm ▸ ((hFiber label).mp hx).1)

model_hypotheses ForcingAssignmentCovariance.diagramFibers :=
  (hDiagrams : ForcingDiagramCarrier.Carrier (env (rho 0)) (env I) (env diagrams))
  (hObj : MapsTo (env diagrams) (env objImage) (env objects))
  (hObjects : ForcingLabelSystem.Objects (env (rho 0)) (env diagrams) (env objects))
  (hCommon : ForcingConcreteLabels.CommonFibers (env (rho 0)) (env I) (env mul) (env objects) (env maps))

model_theorem preliminaryPoint_move ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group r idx U ranks selection rankBound labelSet tab ac d movedD vertex movedVertex tau movedTau label diagrams objImage objects maps movedLabel : Fin k)
    ⟪ForcingWorksCovariance.covarianceSystem⟫
    ⟪omegaAndHartogsCardinal⟫
    ⟪smallDiagramAndOmega⟫
    ⟪mergersAndRows⟫
    ⟪boundedLabels⟫
    ⟪stabilizerSupport⟫
    ⟪ForcingGermCovariance.germTransport⟫
    ⟪ForcingAssignmentCovariance.diagramFibers⟫
    (hRootFiber : VertexFiber (env (rho 0)) (env mul) (env objects) (env maps) (env root) (env labelSet))
    (hLabelMove : PureKuratowski.PairMember M (env label) (env movedLabel) (env pi))
    (hPreliminary : Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env d) (env vertex) (env label) (env tau)) :
    Preliminary hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r (env movedD) (env movedVertex) (env movedLabel) (env movedTau) := by
  have hFixed := tail_fixes_label hM hDiagrams hObj hObjects hCommon hRootFiber hChain
    ((hGroup (env pi)).mp hpiGroup).2 hPreliminary.1
  have he := ForcingConditionGraphs.function_unique hData.2.2.1.1.1 hLabelMove hFixed
  have hMoved := ForcingGermCovariance.preliminary_permute hM hChoice env rho I K B w G F mul one mu history kappa mark H C incoming base q A Hq labelMap top bit labels E bound pi inv c act ai zero root vertices chain names codes order group r idx U ranks selection rankBound labelSet tab ac d movedD vertex movedVertex tau movedTau label
    hm hJ hData hw hMu hI hSmallD hSmall hMergers hRow hLabelMap hTop hLabels hLabelBound hBound
    hq hA hHq hE hChain hCarrier hGroup hpiGroup hc hdd hRoot hFamily hType hMove hTau hPreliminary
  exact he.symm ▸ hMoved

end PPAC.Migration.ForcingAssignmentCovariance
