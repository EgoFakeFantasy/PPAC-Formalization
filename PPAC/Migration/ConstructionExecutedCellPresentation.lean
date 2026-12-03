/- Pinned BlockTowers.request_rangeAttachment / Saturation.blockStage_step.
Read the SAME SelectedAt execution, original scheduled request, old inclusion,
word carrier, multiplication, and root graph. Assemble the existing concrete
presentations from retained OperationSource/Done fields; no new cell or
replacement execution is selected. Consumer: actual rangeAttachment. -/
import PPAC.Migration.ConstructionCellSimulationEquiv
import PPAC.Migration.ConstructionTowerExecution

namespace PPAC.Migration.ConstructionExecutedCellPresentation
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingDiagramPoset (LeftCancelMonoid)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def MergerData (w n D mul e zero P W G unit O roots : M.Carrier .set) : Prop :=
  ∃ C L projection A T B,
    ConstructionMergerPushout.Presentation w n zero D mul e P C L projection A W T B G unit O roots

/-- Keep the original roots graph. Its MapsTo field comes from Done; only
its existing algebra laws are repackaged using the established producers. -/
theorem merger (hM : FirstOrder.Theory.Models M nativeZF)
    {w n D mul e zero P W G unit O roots : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hO : MapsTo D W O) (hRoots : MapsTo n W roots)
    (hSource : ConstructionOperationSource.Merger w n D mul e zero P W G unit O roots) :
    MergerData w n D mul e zero P W G unit O roots := by
  obtain ⟨hP,_,C,L,projection,K,A,I,T,B,hC,hp,hL,hProjection,hEq,_,_,hAction,_,hCopy,
    hW,_,hT,hWordAction,hWordFree,hB,hG,hProduct,hUnit,hOld,hRootGraph,_⟩ := hSource
  have hUW := ConstructionMergerWordMonoid.unit_laws hM hw hz hzw hm hW hT hWordFree hWordAction hProduct hUnit
  have hAssoc := ConstructionMergerWordMonoid.associative hM hw hz hzw hW hB hG hT hWordFree hWordAction hProduct
  have hOH : ConstructionProbePushout.Hom D W mul G e unit O :=
    ⟨hO,(hOld e unit).mpr hUnit,ConstructionMergerOldEmbedding.preserves_products hOld hWordAction hProduct⟩
  exact ⟨C,L,projection,A,T,B,hm,hP,hC,hL,hp,hProjection,hEq,hAction,hCopy,hW,hWordAction,hProduct,
    hUnit,hUW,hAssoc,hB,hG,hOld,hOH,hRoots,hRootGraph⟩

end PPAC.Migration.ConstructionExecutedCellPresentation
