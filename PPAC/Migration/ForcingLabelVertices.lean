/- Fixed OrbitAssignments.labelVertex/labelVertex_mem/labelVertex_arrow:523-552.
Use the actual label-system availability ideal and literal label at the same
root extension. Reuse native ideal/fiber constructors and availability_sub. -/
import PPAC.Migration.ForcingLabelSystem
import PPAC.Migration.ForcingComponentFibers

namespace PPAC.Migration.ForcingLabelVertices
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingDiagramOrder (Sub Le Product)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionComponentVertices (Vertex Arrow)
open ConstructionComponentCarrier (Code)
open ForcingSystemAvailability (Carrier)
set_option maxRecDepth 32768
set_option maxHeartbeats 500000

def LabelVertex (D I mul q objects maps r a j v : M.Carrier .set) : Prop :=
  ∃ U, Code v r a U ∧ Vertex D I mul q r a U ∧ Carrier D mul objects maps r j a U

theorem labelVertex_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q objects maps r a j v w : M.Carrier .set}
    (hv : LabelVertex D I mul q objects maps r a j v) (hw : LabelVertex D I mul q objects maps r a j w) : v = w := by
  obtain ⟨U,hv,_,hU⟩ := hv
  obtain ⟨V,hw,_,hV⟩ := hw
  have e := (ModelTransfer.extensionality hM).eq_of_same_members U V (fun n => (hU n).trans (hV n).symm)
  exact ConstructionComponentCarrier.code_unique hM (e ▸ hv) hw

theorem construct (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q diagrams objImage objects S mapImage maps r Or a label : M.Carrier .set}
    (hm : LeftCancelMonoid D mul one)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hArrows : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hMapFamily : ForcingLabelSystem.Maps objects S maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a D)
    (hRoot : Sub D mul r a q)
    (hj : (Project.FirstOrderSemantics.reduct M).mem label Or) :
    ∃ v X, LabelVertex D I mul q objects maps r a label v ∧
      ForcingComponentFibers.VertexFiber D mul objects maps v X ∧ (Project.FirstOrderSemantics.reduct M).mem label X := by
  have hSys := ForcingLabelSystem.system_of_families hObj hObjects hMapFamily
  obtain ⟨U,hU,hIdeal⟩ := ForcingSystemAvailability.all_ideals hM hm hDiagrams hObj hArrows hMaps hSys r Or a label hr hj ha
  obtain ⟨v,hCode⟩ := ConstructionComponentCarrier.code_total hM r a U
  obtain ⟨X,hX⟩ := ForcingSystemFibers.exists_fiber hM D mul objects maps r Or a U
  have hrI := (hDiagrams r).mp (ForcingConditionGraphs.function_input hObj.1 hr)
  exact ⟨v,X,⟨U,hCode,⟨hrI,hRoot,hIdeal⟩,hU⟩,⟨r,a,U,Or,hCode,hr,hX⟩,(hX label).mpr ⟨hj,hU⟩⟩

/-- Actual label-system contraction. The ideal equality is the existing availability_sub. -/
theorem arrow_at (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q diagrams objImage objects S mapImage maps r Or a label s Os b U V : M.Carrier .set}
    (hm : LeftCancelMonoid D mul one)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hArrows : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hMapFamily : ForcingLabelSystem.Maps objects S maps)
    (hr : PureKuratowski.PairMember M r Or objects) (hs : PureKuratowski.PairMember M s Os objects)
    (hv : Vertex D I mul q r a U) (hw : Vertex D I mul q s b V)
    (hU : Carrier D mul objects maps r label a U) (hV : Carrier D mul objects maps s label b V)
    (hj : (Project.FirstOrderSemantics.reduct M).mem label Os) (hrs : Le D mul r s) :
    ∃ n, Arrow D mul r U s V n := by
  obtain ⟨n,hn,hSub⟩ := hrs
  have hSys := ForcingLabelSystem.system_of_families hObj hObjects hMapFamily
  obtain ⟨z,f,hz,hf,_⟩ := ForcingSystemAvailability.exists_map hM hObj hArrows hMaps hSys hr hs ⟨n,hn,hSub⟩
  have hId := (ForcingLabelSystem.map_data hObj hMapFamily hs hr hz hf).2
  have hLabelEdge := (hId label label).mpr ⟨hj,rfl⟩
  obtain ⟨c,hc,hprod⟩ := (hm.2.1 n hn).1 b hw.2.2.2.1
  have hSubRoot := ForcingDiagramPoset.sub_sub hm hn hw.2.2.2.1 hprod hSub hw.2.1
  have e := ForcingDiagramPoset.index_unique hm hv.1 hc hv.2.2.2.1 hSubRoot hv.2.1
  have hna : Product mul n b a := e ▸ hprod
  have hAvail := (ForcingSystemFibers.available_iff_at_sub hM hDiagrams hObj hMaps hs hSub hz hf).mpr ⟨label,hj,hLabelEdge⟩
  have hnU := (hU n).mpr ⟨hn,⟨b,hw.2.2.2.1,hna⟩,hAvail⟩
  exact ⟨n,hnU,hSub,ForcingSystemFibers.availability_sub hM hm hDiagrams hObj hArrows hMaps hSys
    hr hs hn hw.2.2.2.1 hna hSub hz hf hLabelEdge hU hV⟩

theorem labelVertex_arrow (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q diagrams objImage objects S mapImage maps r Or a label v old s b V X : M.Carrier .set}
    (hm : LeftCancelMonoid D mul one)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hArrows : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hMapFamily : ForcingLabelSystem.Maps objects S maps)
    (hr : PureKuratowski.PairMember M r Or objects)
    (hv : LabelVertex D I mul q objects maps r a label v)
    (hOldCode : Code old s b V) (hOldVertex : Vertex D I mul q s b V)
    (hFiber : ForcingComponentFibers.VertexFiber D mul objects maps old X)
    (hj : (Project.FirstOrderSemantics.reduct M).mem label X) (hrs : Le D mul r s) :
    ∃ n, ConstructionComponentCofinal.EncodedArrow D I mul q v old n := by
  obtain ⟨U,hCode,hVertex,hU⟩ := hv
  obtain ⟨t,c,W,Os,hCode',ht,hX⟩ := hFiber
  obtain ⟨es,eb,eV⟩ := ConstructionComponentCarrier.code_injective hCode' hOldCode
  have hs : PureKuratowski.PairMember M s Os objects := es ▸ ht
  have hjOs := ((hX label).mp hj).1
  have hV : Carrier D mul objects maps s label b V := by simpa only [es,eb,eV] using ((hX label).mp hj).2
  obtain ⟨n,hArrow⟩ := arrow_at hM hm hDiagrams hObj hObjects hArrows hMaps hMapFamily hr hs hVertex hOldVertex hU hV hjOs hrs
  exact ⟨n,r,a,U,s,b,V,hCode,hOldCode,hVertex,hOldVertex,hArrow⟩

end PPAC.Migration.ForcingLabelVertices
