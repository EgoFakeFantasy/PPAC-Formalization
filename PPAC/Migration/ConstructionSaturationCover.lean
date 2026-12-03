/- Pinned ContinuousTower.exists_rep / CompleteRounds.Saturation.countable_stage.
Read the SAME actual internal recursive history at its actual limit row.
No supplied coverage, external stages or replacement colimit. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionSaturationBoundedness

namespace PPAC.Migration.ConstructionSaturationCover
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid row_field)
open ForcingSupportSize (Small)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u K mu B history : M.Carrier .set}

def Representative (history F kappa x : M.Carrier .set) : Prop :=
  ∃ i N m v a W V incoming base leg y,
    (Project.FirstOrderSemantics.reduct M).mem i kappa ∧
    Row history i N m v a W V incoming base i ∧
    ForcingDiagramOrder.Product F i kappa leg ∧
    (Project.FirstOrderSemantics.reduct M).mem y N ∧ PureKuratowski.PairMember M y x leg

theorem exists_rep (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {P F kappa N m v a W V incoming base x : M.Carrier .set}
    (hCtx : ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B)
    (hRec : ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history)
    (hF : ConstructionTowerTransitions.Matrix B history zero P F)
    (hLimit : (Project.FirstOrderSemantics.reduct M).IsLimitOrdinal kappa)
    (hk : (Project.FirstOrderSemantics.reduct M).mem kappa B)
    (hRow : Row history kappa N m v a W V incoming base kappa)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x N) :
    Representative history F kappa x := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let rawM := Project.FirstOrderSemantics.reduct M
  have hCtxCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,hz,_,_,_,_,_,_,hB,_⟩ := hCtxCopy
  have hValid := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).1
  obtain ⟨code,hCode,hTargetPack⟩ := hRow
  obtain ⟨prior,hRestrict,hOp⟩ := hRec.2 kappa hk code hCode
  have hPriorRec := Structure.IsRecursiveSequence.restriction hRec hk hRestrict
  have hPrior := ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hPriorRec (hB.transitive kappa hk)
  have hCase := (ConstructionSaturationIteration.valid_step hM hOrder hChoice hCtx
    ⟨hLimit.1,hk,hPrior.1,hPrior.2⟩ hOp).1
  rcases hCase with ⟨he,_⟩ | ⟨_,prev,hSucc,_⟩ | ⟨_,_,hValue⟩
  · obtain ⟨q,hq⟩ := hLimit.2.1
    exact False.elim (hz q (he ▸ hq))
  · obtain ⟨larger,hl,hpl⟩ := hLimit.2.2 prev hSucc.predecessor_mem
    rcases (hSucc larger).mp hl with hlp | he
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) prev
        ((hLimit.1.mem hSucc.predecessor_mem).transitive larger hlp prev hpl))
    · have eq := hZF.1.eq_of_same_members larger prev he
      subst larger
      exact False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) prev hpl)
  · obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P0,F0,hCharts,_,_,
      L,G,unitL,markL,HL,LC,Legs,baseL,next,identity,NewDomains,NewOut,hResult,_,hSelf,hPack⟩ := hValue
    have eqN := (ConstructionRoundSelection.pack_injective hPack hTargetPack).1
    subst N
    obtain ⟨rep,projection,Bproduct,hRep,hProjectionMap,hCarrier,hProjection,hBproduct,hG,hGraph,
      hUnit,hMark,hWeights,hObj,hCocone,hFull,hProfiles,hBase,hNatural,hBaseProfiles,hColimit,hCard,hUnique⟩ := hResult
    obtain ⟨p,hp,hpx⟩ := ConstructionDirectedLimitCarrier.projection_onto hCarrier hProjection hx
    obtain ⟨i,y,⟨hi,A,hAi,hy⟩,hCodeP⟩ := (hRep p).mp hp
    obtain ⟨leg,hLeg,_⟩ := hCocone.1.1.2 i hi
    have hyx : PureKuratowski.PairMember M y x leg :=
      (hCocone.2.2 i A leg hi hAi hLeg y x).mpr ⟨hy,p,hCodeP,hpx⟩
    obtain ⟨N0,m0,v0,a0,W0,V0,in0,b0,hSourceRow⟩ := hPrior.1.1.2 i hi
    have hN0 := ConstructionTowerHistory.chart_of_row 0 hCharts.1 hi hSourceRow
    have eqA := ForcingConditionGraphs.function_unique hCharts.1.1 hAi hN0
    subst A
    have hGlobalRow : Row history i N0 m0 v0 a0 W0 V0 in0 b0 i := by
      obtain ⟨c,hc,hp⟩ := hSourceRow
      exact ⟨c,((hRestrict.2 i c).mp hc).2,hp⟩
    obtain ⟨_,_,_,_,_,hNewGraph,_⟩ := hSelf
    have hNewLeg := (hNewGraph i leg).mpr (Or.inl hLeg)
    have hFinalRow : Row history kappa L G unitL markL HL LC NewOut baseL kappa :=
      ⟨code,hCode,hPack⟩
    have hGlobalLeg : ForcingDiagramOrder.Product F i kappa leg :=
      (ConstructionTowerTransitions.matrix_at hValid.1 hF (hB.transitive kappa hk i hi) hk
        (Or.inl hi) (row_field 6 hFinalRow)).mpr hNewLeg
    exact ⟨i,N0,m0,v0,a0,W0,V0,in0,b0,leg,y,hi,hGlobalRow,hGlobalLeg,hy,hyx⟩


def Birth (F kappa input a i : M.Carrier .set) : Prop :=
  ∃ x leg y, PureKuratowski.PairMember M a x input ∧
    ForcingDiagramOrder.Product F i kappa leg ∧ PureKuratowski.PairMember M y x leg

def birth {m : Nat} (F kappa input a i : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE
    (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge input.succ.succ.succ a.succ.succ.succ 2))
      (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product F.succ.succ.succ i.succ.succ.succ kappa.succ.succ.succ 1))
        (ProjectSyntax.encode id (Source.SetLanguage.edge 1 0 2))))))

interpret_project_formula birth {m} (F kappa input a i) ↔ Birth
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingDiagramOrder.product_semantics (M := M)]

def preimage {m : Nat} (input leg a y : Fin m) : Project.Formula 1 m :=
  .existsE (.conj
    (ProjectSyntax.encode id (Source.SetLanguage.edge input.succ a.succ 0))
    (ProjectSyntax.encode id (Source.SetLanguage.edge leg.succ y.succ 0)))

theorem preimage_freeClosed {m : Nat} (input leg a y : Fin m) :
    (preimage input leg a y).FreeClosed := by
  simp -implicitDefEqProofs [preimage,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

theorem preimage_semantics (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m) (input leg a y : Fin m) :
    Project.Formula.satisfies env (preimage input leg a y) ↔
      ∃ x, PureKuratowski.PairMember M (env.bound a) x (env.bound input) ∧
        PureKuratowski.PairMember M (env.bound y) x (env.bound leg) := by
  simp only [preimage,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),KuratowskiZF.source_edge]
  rfl

def Factor (history F kappa A input : M.Carrier .set) : Prop :=
  ∃ j N m v a W V incoming base leg lift,
    (Project.FirstOrderSemantics.reduct M).mem j kappa ∧
    Row history j N m v a W V incoming base j ∧
    ForcingDiagramOrder.Product F j kappa leg ∧ ForcingSupportSize.MapsTo A N lift ∧
    ConstructionProbeMappedPath.NodeMap lift leg input

theorem exists_factor (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {P F kappa N m v a W V incoming base A input : M.Carrier .set}
    (hCtx : ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B)
    (hRec : ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history)
    (hF : ConstructionTowerTransitions.Matrix B history zero P F)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w kappa)
    (hRegular : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa)
    (hk : (Project.FirstOrderSemantics.reduct M).mem kappa B)
    (hRow : Row history kappa N m v a W V incoming base kappa)
    (hSmall : ForcingSupportSize.Small A w) (hInput : ForcingSupportSize.MapsTo A N input) :
    Factor history F kappa A input := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let rawM := Project.FirstOrderSemantics.reduct M
  let I := KuratowskiZF.interpretation hM
  have hCtxCopy := hCtx
  obtain ⟨hw,_,_,_,_,_,_,_,_,_,_,_,_,_,hB,_⟩ := hCtxCopy
  have hValid := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).1
  let birthSchema : Project.BinarySchema 3 :=
    { body := birth 2 3 4 1 0, freeClosed := birth_freeClosed .. }
  let birthEnv : SetTheory.Env rawM 3 :=
    { bound := fun n => match n.val with | 0 => F | 1 => kappa | _ => input
      free := fun _ => zero }
  have hBirth a i : birthSchema.denote birthEnv a i ↔ Birth F kappa input a i :=
    birth_semantics hM (birthEnv.push a |>.push i) 2 3 4 1 0
  obtain ⟨birthMap,hBirthMap,hBirthValues⟩ := ExistingSmallUnion.uniformize_formula_l I
    (ConstructionDirectedCardinality.models_zfc hM hChoice) birthSchema birthEnv
    (X := A) (Y := kappa) (by
      intro a ha
      obtain ⟨x,hax,_⟩ := hInput.1.2 a ha
      obtain ⟨i,N0,m0,v0,a0,W0,V0,in0,b0,leg,y,hi,_,hLeg,_,hyx⟩ :=
        exists_rep hM hOrder hChoice hCtx hRec hF hRegular.isLimitOrdinal hk hRow (hInput.2 a x hax)
      exact ⟨i,hi,(hBirth a i).mpr ⟨x,leg,y,hax,hLeg,hyx⟩⟩)
  obtain ⟨j,hj,hBound⟩ := ConstructionSaturationBoundedness.countable_bounded hM hw hHartogs
    hRegular hSmall hBirthMap
  have hjB := hB.transitive kappa hk j hj
  obtain ⟨Nj,mj,vj,aj,Wj,Vj,Ij,bj,hRowJ⟩ := hValid.1.2 j hjB
  have hRows := ConstructionTowerValidity.incoming_rows hM hValid
  have leg_exists (i j) (hi : rawM.mem i B) (hj : rawM.mem j B) :
      ∃ leg, ForcingDiagramOrder.Product F i j leg := by
    obtain ⟨leg,hleg⟩ := ConstructionTowerTransitions.leg_total (zero := zero) (i := i) hValid.1 hRows hj
    exact ⟨leg,(hF.2.2 i j leg).mpr ⟨hi,hj,hleg⟩⟩
  obtain ⟨leg,hLeg⟩ := leg_exists j kappa hjB hk
  have hLegIn := (ConstructionTowerTransitions.matrix_at hValid.1 hF hjB hk (Or.inl hj)
    (row_field 6 hRow)).mp hLeg
  have hMap := (hValid.2.2.1 j kappa Nj mj vj aj Wj Vj Ij bj N m v a W V incoming base leg
    hjB hk (Or.inl hj) hRowJ hRow hLegIn).1.1.1.1
  have hInjection := (hValid.2.2.1 j kappa Nj mj vj aj Wj Vj Ij bj N m v a W V incoming base leg
    hjB hk (Or.inl hj) hRowJ hRow hLegIn).1.1.1
  have hPreimages : ∀ a, rawM.mem a A → ∃ y, rawM.mem y Nj ∧
      ∃ x, PureKuratowski.PairMember M a x input ∧ PureKuratowski.PairMember M y x leg := by
    intro a ha
    obtain ⟨i,hi,hai⟩ := hBirthMap.2.2 a ha
    obtain ⟨x,oldLeg,y,hax,hOldLeg,hyx⟩ := (hBirth a i).mp (hBirthValues a i hai)
    have hiB := hB.transitive kappa hk i hi
    have hij : ConstructionTowerTransitions.Before i j := (hBound a i hai).elim Or.inr Or.inl
    obtain ⟨middle,hMiddle⟩ := leg_exists i j hiB hjB
    have hMiddleIn := (ConstructionTowerTransitions.matrix_at hValid.1 hF hiB hjB hij
      (row_field 6 hRowJ)).mp hMiddle
    have hOldIn := (ConstructionTowerTransitions.matrix_at hValid.1 hF hiB hk (Or.inl hi)
      (row_field 6 hRow)).mp hOldLeg
    have hComposition := hValid.2.2.2.1 i j kappa Ij incoming middle leg oldLeg
      hiB hjB hk hij (Or.inl hj) (row_field 6 hRowJ) (row_field 6 hRow)
      hMiddleIn hLegIn hOldIn
    obtain ⟨z,_,hzx⟩ := (hComposition y x).mp hyx
    exact ⟨z,ForcingConditionGraphs.function_input hMap.1 hzx,x,hax,hzx⟩
  let liftSchema : Project.BinarySchema 2 :=
    { body := preimage 2 3 1 0, freeClosed := preimage_freeClosed .. }
  let liftEnv : SetTheory.Env rawM 2 :=
    { bound := fun n => if n.val = 0 then input else leg, free := fun _ => zero }
  have hLift a y : liftSchema.denote liftEnv a y ↔
      ∃ x, PureKuratowski.PairMember M a x input ∧ PureKuratowski.PairMember M y x leg :=
    preimage_semantics hM (liftEnv.push a |>.push y) 2 3 1 0
  obtain ⟨lift,hLiftMap,hLiftGraph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I liftSchema liftEnv
    (source := A) (target := Nj)
    (by intro a ha; obtain ⟨y,_,hy⟩ := hPreimages a ha; exact ⟨y,(hLift a y).mpr hy⟩)
    (by
      intro a ha y z hy hz
      obtain ⟨x,hax,hyx⟩ := (hLift a y).mp hy
      obtain ⟨x',hax',hzx⟩ := (hLift a z).mp hz
      have ex := ForcingConditionGraphs.function_unique hInput.1 hax' hax
      exact hInjection.2 y z x hyx (ex ▸ hzx))
    (by
      intro a y ha hy
      obtain ⟨x,_,hyx⟩ := (hLift a y).mp hy
      exact ForcingConditionGraphs.function_input hMap.1 hyx)
  refine ⟨j,Nj,mj,vj,aj,Wj,Vj,Ij,bj,leg,lift,hj,hRowJ,hLeg,
    (ForcingSupportSize.native_mapsTo hM A Nj lift).mpr hLiftMap,?_⟩
  intro a x
  constructor
  · intro hax
    obtain ⟨y,_,hay⟩ := hLiftMap.2.2 a (ForcingConditionGraphs.function_input hInput.1 hax)
    obtain ⟨x',hax',hyx'⟩ := (hLift a y).mp ((hLiftGraph a y).mp hay).2
    have ex := ForcingConditionGraphs.function_unique hInput.1 hax' hax
    exact ⟨y,hay,ex ▸ hyx'⟩
  · rintro ⟨y,hay,hyx⟩
    obtain ⟨x',hax',hyx'⟩ := (hLift a y).mp ((hLiftGraph a y).mp hay).2
    have ex := ForcingConditionGraphs.function_unique hMap.1 hyx' hyx
    exact ex ▸ hax'


/-- Coverage of every internal countable family at the actual final row. -/
def Covered (w history F kappa : M.Carrier .set) : Prop :=
  ∀ N m v a W V incoming base A input,
    Row history kappa N m v a W V incoming base kappa →
    ForcingSupportSize.Small A w → ForcingSupportSize.MapsTo A N input →
      Factor history F kappa A input

/-- Quantify the SAME actual recursive history and its SAME matrix.
This universal property applies in particular to the constructed tower. -/
def AllHistoriesCovered (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu kappa B : M.Carrier .set) : Prop :=
  ∀ history P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history →
    ConstructionTowerTransitions.Matrix B history zero P F → Covered w history F kappa

def CoveredTower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  ConstructionSaturationIndex.Tower hM w Q R top D mul e mark H C zero one u K mu kappa B ∧
  AllHistoriesCovered hM w Q R top D mul e mark H C zero one K mu kappa B

theorem tower_covered (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {kappa : M.Carrier .set}
    (hTower : ConstructionSaturationIndex.Tower hM w Q R top D mul e mark H C zero one u K mu kappa B) :
    CoveredTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  refine ⟨hTower,?_⟩
  intro history P F hRec hF N m v a W V incoming base A input hRow hSmall hInput
  exact exists_factor hM hOrder hChoice hTower.2.1 hRec hF hTower.1.1 hTower.1.2.1
    hTower.1.2.2.2.1.predecessor_mem hRow hSmall hInput

theorem exists_covered_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : Small D mu) (hKSmall : Small K mu) (hOmegaOne : ConstructionSaturationIndex.OmegaOneLe hM w mu) :
    ∃ kappa B, CoveredTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationIndex.exists_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_covered hM hOrder hChoice hTower⟩




end PPAC.Migration.ConstructionSaturationCover
