/- Consume the existing concrete selector construction in the SAME fixed
Cohen presentation used by OrbitAssignments and AssignedGraphs. Literal one/two
and Cartesian carriers are aligned by extensional uniqueness; no new selector. -/
import PPAC.Migration.ConstructionConcreteSelector

namespace PPAC.Migration.ConstructionSelectorPresentation
ppac_model M in_universe u
open ConstructionConcreteSelector (Result resultFormula resultFormula_freeClosed resultFormula_semantics)
open ConstructionTowerHistory (Row)
open ForcingSupportSize (Injection)
open ForcingCohenCoordinates (Cartesian)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem construction_in_presentation (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q values top mul unit mark H C zero one u K mu B history P outerF kappa V GV e markV HV CV terminalLegs baseV labels q root vertices chain high bits coords space : M.Carrier .set}
    (hctx : ConstructionSaturationIterationCases.Context hM w Q values top w mul unit mark H C zero one u K mu B)
    (hrec : ConstructionSaturationIteration.Recursive hM w Q values top w mul unit mark H C zero one K mu B B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : ConstructionTowerTransitions.Matrix B history zero P outerF)
    (hr : Row history kappa V GV e markV HV CV terminalLegs baseV kappa)
    (hX : ConstructionComponentCarrier.Carrier V labels GV q vertices)
    (hC : ConstructionComponentCofinal.Chain w V labels GV q zero root vertices chain)
    (hq : Injection V labels q)
    (hHigh : (Project.FirstOrderSemantics.reduct M).SuccessorOf high zero)
    (hBits : (Project.FirstOrderSemantics.reduct M).SuccessorOf bits high)
    (hCoords : Cartesian labels kappa coords) (hSpace : Cartesian coords bits space) :
    ∃ group quotient projection reps N X det J O order Psel f,
      Result hM w V labels GV q root chain kappa zero group quotient projection reps N X det J high bits coords space O order Psel f := by
  obtain ⟨group,quotient,projection,reps,N,X,det,J,hi,bits',coords',space',O,order,Psel,f,hResult⟩ :=
    ConstructionConcreteSelector.construction hM hOrder hChoice hctx hrec hindex hf hr hX hC hq
  have hResultCopy := hResult
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hhi,hbits,hcoords,hspace,_⟩ := hResultCopy
  have eHigh : hi = high := (ModelTransfer.extensionality hM).eq_of_same_members hi high
    (fun z => (hhi z).trans (hHigh z).symm)
  have eBits : bits' = bits := by
    apply (ModelTransfer.extensionality hM).eq_of_same_members
    intro z
    have aligned : (Project.FirstOrderSemantics.reduct M).SuccessorOf bits' high := eHigh ▸ hbits
    exact (aligned z).trans (hBits z).symm
  have eCoords : coords' = coords := (ModelTransfer.extensionality hM).eq_of_same_members coords' coords
    (fun z => (hcoords z).trans (hCoords z).symm)
  have eSpace : space' = space := by
    apply (ModelTransfer.extensionality hM).eq_of_same_members
    intro z
    have aligned : Cartesian coords bits space' := by simpa only [eCoords,eBits] using hspace
    exact (aligned z).trans (hSpace z).symm
  refine ⟨group,quotient,projection,reps,N,X,det,J,O,order,Psel,f,?_⟩
  simpa only [eHigh,eBits,eCoords,eSpace] using hResult

end PPAC.Migration.ConstructionSelectorPresentation
