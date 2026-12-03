/- Pinned ConstructionIteration limit case / Round.underFunctor:
instantiate the EXISTING canonical Under-base producer using the ACTUAL
record-history tables, with every weighted diagram premise derived from
pointwise validity. No given diagram/tower/limit in the public constructor. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionTowerDiagram

namespace PPAC.Migration.ConstructionTowerHistoryLimit
ppac_model M in_universe u
open ConstructionTowerValidity (Valid)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C J S zero : M.Carrier .set}

def Value (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C J S zero output : M.Carrier .set) : Prop :=
  ∃ Domains Muls Units Marks Heights Costs Incoming Origins Times E P F,
    ConstructionTowerHistory.Charts J S Domains Muls Units Marks Heights Costs Incoming Origins Times ∧
    ConstructionTowerTransitions.Order J E ∧ ConstructionTowerTransitions.Matrix J S zero P F ∧
    ConstructionTowerCanonicalLimit.Value hM J E Domains F Muls Units w Q R top Heights Costs Marks Origins
      D mul e mark H C output

theorem exists_value (hM : FirstOrder.Theory.Models M nativeZF)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i J)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R) (hTop : ConstructionRealCuts.Cut hM w Q top)
    (zero : M.Carrier .set) :
    ∃ output, Value hM w Q R top D mul e mark H C J S zero output := by
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,hData⟩ :=
    ConstructionTowerDiagram.exists_data hM zero hJ hV
  obtain ⟨hIndex,hT,hFam,hHom,hCons,hWH,hWC,hSH,hSC,hHB,hCB,hUniform,hSup,hCon,hJoins,
    hMarks,hMarkStable,hProfiles,hOrigins,hNat,hOP⟩ := hData
  obtain ⟨output,hValue,_⟩ := ConstructionTowerCanonicalLimit.exists_value hM
    J E Domains F Muls Units w Q R top Heights Costs Marks Origins D mul e mark H C
    hne hIndex hT hFam hHom hCons hw hQ hR hTop hWH hWC hSH hSC hHB hCB hUniform hSup
    hCon hJoins hMarks hMarkStable hProfiles hOrigins hNat hOP hJ
  exact ⟨output,Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,hValue⟩

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i J)
    {x y : M.Carrier .set}
    (hx : Value hM w Q R top D mul e mark H C J S zero x)
    (hy : Value hM w Q R top D mul e mark H C J S zero y) : x = y := by
  obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,hE,hF,hx⟩ := hx
  obtain ⟨Domains',Muls',Units',Marks',Heights',Costs',Incoming',Origins',Times',E',P',F',hCharts',hE',hF',hy⟩ := hy
  have hChartsCopy := hCharts
  obtain ⟨cD,cm,ce,ca,cH,cC,cI,cO,cT⟩ := hCharts
  obtain ⟨cD',cm',ce',ca',cH',cC',cI',cO',cT'⟩ := hCharts'
  have eqDomains := ConstructionTowerHistory.chart_unique hM 0 cD' cD
  subst Domains'
  have eqMuls := ConstructionTowerHistory.chart_unique hM 1 cm' cm
  subst Muls'
  have eqUnits := ConstructionTowerHistory.chart_unique hM 2 ce' ce
  subst Units'
  have eqMarks := ConstructionTowerHistory.chart_unique hM 3 ca' ca
  subst Marks'
  have eqHeights := ConstructionTowerHistory.chart_unique hM 4 cH' cH
  subst Heights'
  have eqCosts := ConstructionTowerHistory.chart_unique hM 5 cC' cC
  subst Costs'
  have eqIncoming := ConstructionTowerHistory.chart_unique hM 6 cI' cI
  subst Incoming'
  have eqOrigins := ConstructionTowerHistory.chart_unique hM 7 cO' cO
  subst Origins'
  have eqTimes := ConstructionTowerHistory.chart_unique hM 8 cT' cT
  subst Times'
  have eqE := ConstructionTowerTransitions.order_unique hM hE' hE
  subst E'
  obtain ⟨eqP,eqF⟩ := ConstructionTowerTransitions.matrix_unique hM hF' hF
  subst P'; subst F'
  have hData := ConstructionTowerDiagram.data_of_valid hM hJ hV hChartsCopy hE hF
  exact ConstructionTowerCanonicalLimit.value_unique hM hne hData.2.2.1 hx hy


project_model value {m} (w Q R top D mul e mark H C J S zero output) ↔ Value hM
  atom_rules []
  using [ConstructionTowerHistory.charts, ConstructionTowerTransitions.order,
    ConstructionTowerTransitions.matrix, ConstructionTowerCanonicalLimit.value]

end PPAC.Migration.ConstructionTowerHistoryLimit
