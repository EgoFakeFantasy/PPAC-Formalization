/- Pinned CellTowers.stepCell: a single complete cell at each active stage,
independent of the queried word. Consumer: global dependencies and restrictions.
Reuse the existing internal Jensen least-element and functional-image proofs. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionStepCell

namespace PPAC.Migration.ConstructionStepCellSelection
ppac_model M in_universe u
open ConstructionFirstAppearance (Cover NewAt Timeline)
open ConstructionTowerHistory (Row)
open ConstructionTowerValidity (Valid)
open ConstructionTowerTransitions (Matrix)
open ForcingConditionGraphs (FunctionOn function_unique)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Candidate (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one V GV unitV I R S i cell : M.Carrier .set) : Prop :=
  ∃ j D T, Cover I R i j ∧ PureKuratowski.PairMember M i D S ∧
    PureKuratowski.PairMember M j T S ∧ D ≠ T ∧
    ConstructionStepCell.Data hM w zero one V GV unitV D T cell

def Picked (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one V GV unitV I R S i cell : M.Carrier .set) : Prop :=
  (Candidate hM w zero one V GV unitV I R S i cell ∧
    ∀ other, Candidate hM w zero one V GV unitV I R S i other →
      ¬ InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M) other cell) ∨
  (¬ ∃ other, Candidate hM w zero one V GV unitV I R S i other) ∧ cell = zero

def Graph (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one V GV unitV I R S cells : M.Carrier .set) : Prop :=
  FunctionOn I cells ∧ ∀ i cell, PureKuratowski.PairMember M i cell cells ↔
    (Project.FirstOrderSemantics.reduct M).mem i I ∧ Picked hM w zero one V GV unitV I R S i cell

/-- ALL words first appearing at i read the SAME cell and local dependency graph. -/
def AtNew (hM : FirstOrder.Theory.Models M nativeZF)
    (w zero one V GV unitV I R S cells : M.Carrier .set) : Prop :=
  ∀ i x, NewAt I R S i x → ∃ cell j D T deps,
    PureKuratowski.PairMember M i cell cells ∧ Cover I R i j ∧
    PureKuratowski.PairMember M i D S ∧ PureKuratowski.PairMember M j T S ∧ D ≠ T ∧
    ConstructionStepCell.Data hM w zero one V GV unitV D T cell ∧
    ConstructionStepCell.DependencyField zero cell deps ∧
    ConstructionCountableConservativeHull.Dependencies w T deps ∧
    (Project.FirstOrderSemantics.reduct M).mem x T ∧ ¬ (Project.FirstOrderSemantics.reduct M).mem x D

def candidate {m : Nat} (w zero one V GV unitV I R S i cell : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.conj (ConstructionFirstAppearance.cover I.succ.succ.succ R.succ.succ.succ i.succ.succ.succ 2) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge S.succ.succ.succ i.succ.succ.succ 1)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge S.succ.succ.succ 2 0)) (.conj (.neg (Project.Formula.extensionalEq (.bound 1) (.bound 0))) (ConstructionStepCell.data w.succ.succ.succ zero.succ.succ.succ one.succ.succ.succ V.succ.succ.succ GV.succ.succ.succ unitV.succ.succ.succ 1 0 cell.succ.succ.succ))))))))

interpret_project_formula candidate {m} (w zero one V GV unitV I R S i cell) ↔ Candidate hM
  closed_with [ConstructionFirstAppearance.cover_freeClosed, ConstructionStepCell.data_freeClosed,
    ProjectSyntax.freeClosed, Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionFirstAppearance.cover_semantics hM, ConstructionStepCell.data_semantics hM]

def picked {m : Nat} (w zero one V GV unitV I R S i cell : Fin m) : Project.Formula 1 m :=
  (.disj (.conj (candidate w zero one V GV unitV I R S i cell) (.forallE (.imp (candidate w.succ zero.succ one.succ V.succ GV.succ unitV.succ I.succ R.succ S.succ i.succ 0) (.neg (InnerModel.js_less_m (.bound 0) (.bound cell.succ)))))) (.conj (.neg (.existsE (candidate w.succ zero.succ one.succ V.succ GV.succ unitV.succ I.succ R.succ S.succ i.succ 0))) (Project.Formula.extensionalEq (.bound cell) (.bound zero))))

interpret_project_formula picked {m} (w zero one V GV unitV I R S i cell) ↔ Picked hM
  closed_with [candidate_freeClosed, InnerModel.js_less_m_freeClosed, Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    candidate_semantics hM, InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))]

def atNew {m : Nat} (w zero one V GV unitV I R S cells : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (ConstructionFirstAppearance.newAt I.succ.succ R.succ.succ S.succ.succ 1 0) (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge cells.succ.succ.succ.succ.succ.succ.succ 6 4)) (.conj (ConstructionFirstAppearance.cover I.succ.succ.succ.succ.succ.succ.succ R.succ.succ.succ.succ.succ.succ.succ 6 3) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge S.succ.succ.succ.succ.succ.succ.succ 6 2)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge S.succ.succ.succ.succ.succ.succ.succ 3 1)) (.conj (.neg (Project.Formula.extensionalEq (.bound 2) (.bound 1))) (.conj (ConstructionStepCell.data w.succ.succ.succ.succ.succ.succ.succ zero.succ.succ.succ.succ.succ.succ.succ one.succ.succ.succ.succ.succ.succ.succ V.succ.succ.succ.succ.succ.succ.succ GV.succ.succ.succ.succ.succ.succ.succ unitV.succ.succ.succ.succ.succ.succ.succ 2 1 4) (.conj (ConstructionStepCell.dependencyField zero.succ.succ.succ.succ.succ.succ.succ 4 0) (.conj (ConstructionCountableConservativeHull.dependencies w.succ.succ.succ.succ.succ.succ.succ 1 0) (.conj (.mem (.bound 5) (.bound 1)) (.neg (.mem (.bound 5) (.bound 2))))))))))))))))))))

theorem picked_unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    {w zero one V GV unitV I R S i x y : M.Carrier .set}
    (hx : Picked hM w zero one V GV unitV I R S i x) (hy : Picked hM w zero one V GV unitV I R S i y) : x = y := by
  rcases hx with ⟨hx,hxmin⟩ | ⟨hnx,rfl⟩
  · rcases hy with ⟨hy,hymin⟩ | ⟨hny,_⟩
    · rcases hOrder.2.2.1 x y with he | hxy | hyx
      · exact he
      · exact False.elim (hymin x hx hxy)
      · exact False.elim (hxmin y hy hyx)
    · exact False.elim (hny ⟨x,hx⟩)
  · rcases hy with ⟨hy,_⟩ | ⟨_,rfl⟩
    · exact False.elim (hnx ⟨y,hy⟩)
    · rfl

theorem picked_total (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (w zero one V GV unitV I R S i : M.Carrier .set) : ∃ cell, Picked hM w zero one V GV unitV I R S i cell := by
  classical
  let schema : Project.UnarySchema 10 := {
    body := candidate 1 2 3 4 5 6 7 8 9 10 0
    freeClosed := candidate_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 10 := {
    bound := (Fin.cases w (Fin.cases zero (Fin.cases one (Fin.cases V (Fin.cases GV (Fin.cases unitV (Fin.cases I (Fin.cases R (Fin.cases S (fun _ => i))))))))))
    free := fun _ => zero }
  have he cell : schema.denote env cell ↔ Candidate hM w zero one V GV unitV I R S i cell :=
    candidate_semantics hM (env.push cell) 1 2 3 4 5 6 7 8 9 10 0
  by_cases hn : ∃ cell, Candidate hM w zero one V GV unitV I R S i cell
  · obtain ⟨cell,hCell,hMin⟩ := ConstructionRoundSelection.least_denote hM hOrder schema env
      (by obtain ⟨cell,hCell⟩ := hn; exact ⟨cell,(he cell).mpr hCell⟩)
    exact ⟨cell,Or.inl ⟨(he cell).mp hCell,fun other hOther => hMin other ((he other).mpr hOther)⟩⟩
  · exact ⟨zero,Or.inr ⟨hn,rfl⟩⟩

theorem exists_graph (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (w zero one V GV unitV I R S : M.Carrier .set) :
    ∃ cells, Graph hM w zero one V GV unitV I R S cells := by
  let schema : Project.BinarySchema 9 := {
    body := picked 2 3 4 5 6 7 8 9 10 1 0
    freeClosed := picked_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 9 := {
    bound := Fin.cases w (Fin.cases zero (Fin.cases one (Fin.cases V (Fin.cases GV
      (Fin.cases unitV (Fin.cases I (Fin.cases R (fun _ => S))))))))
    free := fun _ => zero }
  have he i cell : schema.denote env i cell ↔ Picked hM w zero one V GV unitV I R S i cell :=
    picked_semantics hM ((env.push i).push cell) 2 3 4 5 6 7 8 9 10 1 0
  have ht : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i I → ∃ cell, schema.denote env i cell := by
    intro i _
    obtain ⟨cell,hCell⟩ := picked_total hM hOrder w zero one V GV unitV I R S i
    exact ⟨cell,(he i cell).mpr hCell⟩
  have hu : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i I → ∀ a b,
      schema.denote env i a → schema.denote env i b → a = b :=
    fun _ _ _ _ ha hb => picked_unique hM hOrder ((he _ _).mp ha) ((he _ _).mp hb)
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨A,hA⟩ := ZF.exists_functionalImageOn hZF schema env I ht hu
  obtain ⟨cells,hCells,hGraph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF
    (KuratowskiZF.interpretation hM) schema env ht hu
    (fun i cell hi hc => (hA cell).mpr ⟨i,hi,hc⟩)
  exact ⟨cells,((ForcingSupportSize.native_mapsTo hM I A cells).mpr hCells).1,
    fun i cell => (hGraph i cell).trans (and_congr_right fun _ => he i cell)⟩

/-- Read the already selected record; no choice depending on x. -/
theorem at_new (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero one V GV unitV I R S cells i x : M.Carrier .set}
    (hR : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) R I)
    (hS : FunctionOn I S) (hc : Graph hM w zero one V GV unitV I R S cells)
    (hn : ∃ cell, Candidate hM w zero one V GV unitV I R S i cell)
    (hx : NewAt I R S i x) :
    ∃ cell j D T deps, PureKuratowski.PairMember M i cell cells ∧ Cover I R i j ∧
      PureKuratowski.PairMember M i D S ∧ PureKuratowski.PairMember M j T S ∧ D ≠ T ∧
      ConstructionStepCell.Data hM w zero one V GV unitV D T cell ∧
      ConstructionStepCell.DependencyField zero cell deps ∧
      ConstructionCountableConservativeHull.Dependencies w T deps ∧
      (Project.FirstOrderSemantics.reduct M).mem x T ∧ ¬ (Project.FirstOrderSemantics.reduct M).mem x D := by
  obtain ⟨cell,hCell,_⟩ := hc.1.2 i hx.1
  have hp := ((hc.2 i cell).mp hCell).2
  have hCandidate : Candidate hM w zero one V GV unitV I R S i cell := by
    rcases hp with ⟨h,_⟩ | ⟨h,_⟩
    · exact h
    · exact (h hn).elim
  obtain ⟨j,D,T,hij,hD,hT,hne,hData⟩ := hCandidate
  obtain ⟨deps,hField,hDeps⟩ := ConstructionStepCell.dependencies hM hData
  obtain ⟨_,k,hik,⟨T',hT',hxT'⟩,hnot⟩ := hx
  have hjk : j = k := by
    rcases ConstructionFirstAppearance.cover_le hM hR hij hik.2.1 hik.2.2.1 with he | hlt
    · exact he
    · exact (hik.2.2.2 j hij.2.1 hij.2.2.1 hlt).elim
  subst k
  have hTT : T' = T := function_unique hS hT' hT
  subst T'
  exact ⟨cell,j,D,T,deps,hCell,hij,hD,hT,hne,hData,hField,hDeps,hxT',fun hxD => hnot ⟨D,hD,hxD⟩⟩

theorem assembly (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    {w Q values top D mul e mark H C zero one K mu B history P outerF kappa
      V GV unitV markV HV CV terminalLegs baseV traces Indices A r I R S : M.Carrier .set}
    (hv : Valid hM w Q values top D mul e mark H C B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : Matrix B history zero P outerF)
    (hr : Row history kappa V GV unitV markV HV CV terminalLegs baseV kappa)
    (ht : ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces)
    (hd : ConstructionBlockIndex.Data hM kappa traces Indices A r I R)
    (hg : ConstructionFlatStages.Graph history outerF kappa V zero traces I S) :
    ∃ cells, Graph hM w zero one V GV unitV I R S cells ∧
      AtNew hM w zero one V GV unitV I R S cells := by
  obtain ⟨cells,hCells⟩ := exists_graph hM hOrder w zero one V GV unitV I R S
  refine ⟨cells,hCells,?_⟩
  intro i x hx
  have hn : ∃ cell, Candidate hM w zero one V GV unitV I R S i cell := by
    obtain ⟨_,j,hij,⟨T,hT,hxT⟩,hnot⟩ := hx
    obtain ⟨D,hD,_⟩ := hg.1.2 i hij.1
    have hne : D ≠ T := fun he => hnot ⟨D,hD,he.symm ▸ hxT⟩
    have hStep := ConstructionFlatAttachments.cover_step hM hv hindex hf hr ht hd hg hij hD hT
    obtain ⟨cell,hData⟩ := ConstructionStepCell.from_step hM hOrder ht hStep hne
    exact ⟨cell,j,D,T,hij,hD,hT,hne,hData⟩
  exact at_new hM hd.2.2.2.2.2.2.1 hg.1 hCells hn hx

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q values top D mul e mark H C zero one u K mu B history P outerF kappa
      V mulV unitV markV HV CV terminalLegs baseV : M.Carrier .set}
    (hctx : ConstructionSaturationIterationCases.Context hM w Q values top D mul e mark H C zero one u K mu B)
    (hrec : ConstructionSaturationIteration.Recursive hM w Q values top D mul e mark H C zero one K mu B B history)
    (hindex : ConstructionSaturationIndex.Data hM w mu kappa B)
    (hf : ConstructionTowerTransitions.Matrix B history zero P outerF)
    (hr : Row history kappa V mulV unitV markV HV CV terminalLegs baseV kappa) :
    ∃ traces Indices A r I R S ODomains OE OImages bottom cells,
      ConstructionBlockTraces.Family hM w Q values top zero one K mu history outerF kappa traces ∧
      ConstructionBlockIndex.Data hM kappa traces Indices A r I R ∧
      ConstructionFlatStages.Result history outerF kappa V zero traces I S ∧
      ConstructionBlockContinuity.OuterData B history outerF terminalLegs V ODomains OE OImages ∧
      ConstructionFlatOuter.Bottoms kappa zero S OImages ∧ ConstructionFlatOuter.Covers V I R S ∧
      Timeline hM V I R bottom S ∧
      ConstructionFlatAttachments.Steps hM w Q values top zero one traces V mulV unitV I R S ∧
      Graph hM w zero one V mulV unitV I R S cells ∧ AtNew hM w zero one V mulV unitV I R S cells := by
  obtain ⟨traces,Indices,A,r,I,R,S,ODomains,OE,OImages,bottom,ht,hd,hS,ho,hb,hcovers,hTimeline,hSteps⟩ :=
    ConstructionFlatAttachments.construction hM hOrder hChoice hctx hrec hindex hf hr
  have hv := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice hctx hrec (fun _ h => h)).1
  obtain ⟨cells,hCells,hNew⟩ := assembly hM hOrder hv hindex hf hr ht hd hS.1
  exact ⟨traces,Indices,A,r,I,R,S,ODomains,OE,OImages,bottom,cells,ht,hd,hS,ho,hb,hcovers,hTimeline,hSteps,hCells,hNew⟩

end PPAC.Migration.ConstructionStepCellSelection
