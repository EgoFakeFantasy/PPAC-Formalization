/- Pinned ConcreteSystem.label_arrowMap_val/labelFiberSet_common and
Saturation.labelFiber_cardinal/gluedLabel_cardinal:213-267.
Consume the completed SAME ConstructionConcreteBase.Target; no new saturation,
ideal-probe, cardinal, function or quotient backend. -/
import PPAC.Migration.ForcingLabelCardinality
import PPAC.Migration.ConstructionConcreteBase

namespace PPAC.Migration.ForcingConcreteLabels
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Small)
open ForcingComponentFibers (VertexFiber ArrowMap)
open ConstructionComponentCofinal (EncodedCommon)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem arrow_value {objects S maps v w X Y b x y : M.Carrier .set}
    (hMaps : ForcingLabelSystem.Maps objects S maps) (hb : ArrowMap maps v w X Y b)
    (hxy : PureKuratowski.PairMember M x y b) : x = y := by
  obtain ⟨r,a,U,s,c,V,z,f,_,_,_,hf,hR,_,_⟩ := hb
  obtain ⟨r',s',Or,Os,_,_,_,_,hId⟩ := ((hMaps z f).mp hf).2
  exact ((hId x y).mp (((hR x y).mp hxy).1)).2

theorem related_value {D I mul q objects S maps v X x w Y y : M.Carrier .set}
    (hMaps : ForcingLabelSystem.Maps objects S maps)
    (h : ForcingComponentMatches.Related D I mul q objects maps v X x w Y y) : x = y := by
  obtain ⟨t,Z,n,m,b,c,z,_,_,_,hb,hc,_,hzx,hzy⟩ := h
  exact (arrow_value hMaps hb hzx).symm.trans (arrow_value hMaps hc hzy)

def CommonFibers (D I mul objects maps : M.Carrier .set) : Prop :=
  ∀ q v w X Y, EncodedCommon D I mul q v w →
    VertexFiber D mul objects maps v X → VertexFiber D mul objects maps w Y → X = Y

theorem common_fibers (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)
    (hFamily : ForcingLabelSystem.Maps objects S maps)
    (hSys : ForcingEligibleSystem.System D objects maps) : CommonFibers D I mul objects maps := by
  intro q v w X Y hCommon hX hY
  have hC := ForcingComponentFibers.coherent_of_system hM hm hJ hDiagrams hObj hS hMaps hSys (q := q)
  have hReverse : EncodedCommon D I mul q w v := by
    obtain ⟨r,a,U,s,b,V,hv,hw,hr,hs,h⟩ := hCommon
    exact ⟨s,b,V,r,a,U,hw,hv,hs,hr,ConstructionComponentVertices.common_symm h⟩
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := ForcingComponentMatches.related_onto_common hM hDiagrams hObj hC hReverse hY hX hx
    exact related_value hFamily h ▸ hy
  · intro hx
    obtain ⟨y,hy,h⟩ := ForcingComponentMatches.related_onto_common hM hDiagrams hObj hC hCommon hX hY hx
    exact related_value hFamily h ▸ hy


def commonFibers {m : Nat} (D I mul objects maps : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ConstructionComponentCofinal.encodedCommon D.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ 4 3 2) (.imp (ForcingComponentFibers.vertexFiber D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ objects.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ 3 1) (.imp (ForcingComponentFibers.vertexFiber D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ objects.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ 2 0) (Project.Formula.extensionalEq (.bound 1) (.bound 0))))))))))

def fiberCardinals {m : Nat} (D I mul objects maps mu : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.imp (ConstructionComponentCarrier.encodedVertex D.succ.succ.succ I.succ.succ.succ mul.succ.succ.succ 2 1) (.imp (ForcingComponentFibers.vertexFiber D.succ.succ.succ mul.succ.succ.succ objects.succ.succ.succ maps.succ.succ.succ 1 0) (.conj (Project.Formula.equinumerous PureKuratowskiProject.convention (.bound 0) (.bound mu.succ.succ.succ)) (.existsE (.existsE (.existsE (.conj (ForcingComponentGluing.component D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 objects.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ 4 2) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 0 2 1)) (.conj (ForcingComponentGluing.classes D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 objects.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ 2 1) (.conj (ForcingComponentGluing.projection D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 objects.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ 2 0) (.conj (ForcingComponentGluing.allFiberMaps D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 objects.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ 4 1 0) (.conj (ForcingComponentGluing.commuting D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 objects.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ 1 0) (Project.Formula.equinumerous PureKuratowskiProject.convention (.bound 1) (.bound mu.succ.succ.succ.succ.succ.succ)))))))))))))))))

def labels {m : Nat} (D I mul mu : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (ProjectSyntax.encode id (ForcingDiagramCarrier.carrier D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ 5)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 3 5 4)) (.conj (ForcingLabelSystem.objectFamily D.succ.succ.succ.succ.succ.succ 5 3) (.conj (ProjectSyntax.encode id (ForcingEligibleMapFamily.arrows D.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 5 2)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 0 2 1)) (.conj (ForcingLabelSystem.mapFamily 3 2 0) (.conj (ForcingEligibleSystem.system D.succ.succ.succ.succ.succ.succ 3 0) (.conj (ForcingLabelSystem.centers D.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 3 0) (.conj (commonFibers D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 3 0) (fiberCardinals D.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ 3 0 mu.succ.succ.succ.succ.succ.succ))))))))))))))))

end PPAC.Migration.ForcingConcreteLabels
