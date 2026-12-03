/- Pinned DiagramOrder.ConeIdeal.countable_cofinal_sequence:169 and
SaturatedMonoids.Saturation.ideal_probes:153. Arbitrary internal ideals,
all internal omega indices and ALL final divisors/elements are retained.
The SAME final Probe family is used; no rescheduling or new monoid backend. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionIdealCofinal

namespace PPAC.Migration.ConstructionIdealProbes
ppac_model M in_universe u
open ConstructionRealCuts
open ConstructionBaseMonoid (Divides)
open ConstructionProbeCones (JoinProperty)
open ForcingDiagramOrder (Product)
open ForcingSupportSize (MapsTo Injection)
open ConstructionTowerHistory (Row)
open ConstructionIdealCofinal (Directed Sequence Cofinal)
set_option maxRecDepth 8192

def ConeIdeal (D mul a U : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).MemberSubset U D ∧
  (Project.FirstOrderSemantics.reduct M).mem a D ∧
  (∃ x, (Project.FirstOrderSemantics.reduct M).mem x U) ∧
  (∀ x, (Project.FirstOrderSemantics.reduct M).mem x U → Divides D mul x a) ∧
  (∀ x y, (Project.FirstOrderSemantics.reduct M).mem x D →
    (Project.FirstOrderSemantics.reduct M).mem y U → Divides D mul x y →
      (Project.FirstOrderSemantics.reduct M).mem x U) ∧
  (∀ x y j, (Project.FirstOrderSemantics.reduct M).mem x U →
    (Project.FirstOrderSemantics.reduct M).mem y U →
    (Project.FirstOrderSemantics.reduct M).mem j D → JoinProperty D mul x y j →
      (Project.FirstOrderSemantics.reduct M).mem j U)

theorem directed {D mul e a U : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hU : ConeIdeal D mul a U) : Directed D mul U := by
  refine ⟨hU.1,hU.2.2.1,?_⟩
  intro x y hx hy
  obtain ⟨j,hj,hJoin⟩ := hJ x y a (hU.1 x hx) (hU.1 y hy) hU.2.1
    (hU.2.2.2.1 x hx) (hU.2.2.2.1 y hy)
  have hSelf : Divides D mul j j := ⟨e,hm.1.1,(hm.1.2 j hj j).2.mpr rfl⟩
  exact ⟨j,hU.2.2.2.2.2 x y j hx hy hj hJoin,(hJoin j hj).mpr hSelf⟩

def IdealPath (w D mul e zero a U node : M.Carrier .set) : Prop :=
  ConstructionProbePath.Path w D mul e zero a node ∧ MapsTo w U node ∧ Cofinal w D mul U node

model_theorem countable_cofinal_sequence ⟪modelWithDirectedChoice⟫
    {w Q R top D mul e mark H C U zero a : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hTop : Cut hM w Q top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hU : ConeIdeal D mul a U)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero) :
    ∃ node, IdealPath w D mul e zero a U node := by
  obtain ⟨x,hx⟩ := hU.2.2.1
  have heU := hU.2.2.2.2.1 e x hObj.1.1.1 hx
    ⟨x,hU.1 x hx,(hObj.1.1.2 x (hU.1 x hx) x).1.mpr rfl⟩
  obtain ⟨node,hNode,hZero,hMono,hCof⟩ := ConstructionIdealCofinal.directed_cofinal_sequence
    hM hChoice hw hQ hR hTop hObj (directed hObj.1 hObj.2.2.1 hU) hz heU
  have hToD : MapsTo w D node := ⟨hNode.1,fun i x hix => hU.1 x (hNode.2 i x hix)⟩
  refine ⟨node,⟨hToD,hU.2.1,hZero,?_,?_⟩,hNode,hCof⟩
  · intro i j hi hj hij
    obtain ⟨ni,hni,_⟩ := hNode.1.2 i hi
    obtain ⟨nj,hnj,_⟩ := hNode.1.2 j hj
    obtain ⟨f,hf,hprod⟩ := hMono j hj i ni nj hij hni hnj
    exact ⟨f,ni,nj,hni,hnj,hf,hprod⟩
  · intro i hi
    obtain ⟨ni,hni,_⟩ := hNode.1.2 i hi
    obtain ⟨t,ht,hprod⟩ := hU.2.2.2.1 ni (hNode.2 i ni hni)
    exact ⟨t,ni,hni,ht,hprod⟩

def IdealProbes (K D mul mark a b U : M.Carrier .set) : Prop :=
  ∃ Family, Injection K D Family ∧
    (∀ k p, PureKuratowski.PairMember M k p Family → ∃ exit,
      (Project.FirstOrderSemantics.reduct M).mem exit D ∧ Product mul a mark exit ∧
      Product mul p b exit ∧ ¬ Divides D mul p a ∧
      (∀ x, (Project.FirstOrderSemantics.reduct M).mem x D →
        ((Divides D mul x a ∧ Divides D mul x p) ↔ (Project.FirstOrderSemantics.reduct M).mem x U)) ∧
      (∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → Divides D mul x a →
        ¬ (Project.FirstOrderSemantics.reduct M).mem x U → JoinProperty D mul x p exit)) ∧
    (∀ k l p q, PureKuratowski.PairMember M k p Family → PureKuratowski.PairMember M l q Family →
      k ≠ l → ∃ exit, Product mul a mark exit ∧ JoinProperty D mul p q exit)

model_theorem ideal_probes ⟪modelWithDirectedChoice⟫
    {w Q R top K D mul e mark H C U zero a b : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hTop : Cut hM w Q top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hU : ConeIdeal D mul a U)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hProbes : ∀ node, ConstructionProbePath.Path w D mul e zero a node →
      ConstructionSaturationProbes.Probes w K D mul mark a b node) :
    IdealProbes K D mul mark a b U := by
  obtain ⟨node,hPath,hNode,hCof⟩ := countable_cofinal_sequence hM hChoice hw hQ hR hTop hObj hU hz
  obtain ⟨Family,hInjection,hProfiles,hIndependent⟩ := hProbes node hPath
  refine ⟨Family,hInjection,?_,hIndependent⟩
  intro k p hkp
  obtain ⟨_,_,_,_,_,exit,hExitD,hExit,hProduct,hNot,hDiv,hJoin⟩ := hProfiles k p hkp
  have hProfile x (hx : (Project.FirstOrderSemantics.reduct M).mem x D) :
      (Divides D mul x a ∧ Divides D mul x p) ↔ (Project.FirstOrderSemantics.reduct M).mem x U := by
    constructor
    · intro h
      obtain ⟨i,n,_,hin,hxn⟩ := (hDiv x hx).mp h
      exact hU.2.2.2.2.1 x n hx (hNode.2 i n hin) hxn
    · intro hxU
      exact (hDiv x hx).mpr (hCof x hxU)
  exact ⟨exit,hExitD,hExit,hProduct,hNot,hProfile,fun x hx hxa hxU =>
    hJoin x hx hxa (fun hxp => hxU ((hProfile x hx).mp ⟨hxa,hxp⟩))⟩

def AllIdeals (K history kappa : M.Carrier .set) : Prop :=
  ∀ N mul e mark H C incoming base a b U,
    Row history kappa N mul e mark H C incoming base kappa →
    (Project.FirstOrderSemantics.reduct M).mem b N → b ≠ e →
    ConeIdeal N mul a U → IdealProbes K N mul mark a b U

def AllHistoriesIdeals (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu kappa B : M.Carrier .set) : Prop :=
  ∀ history P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history →
    ConstructionTowerTransitions.Matrix B history zero P F → AllIdeals K history kappa

def IdealTower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  ConstructionSaturationCardinals.CardinalTower hM w Q R top D mul e mark H C zero one u K mu kappa B ∧
    AllHistoriesIdeals hM w Q R top D mul e mark H C zero one K mu kappa B

model_theorem tower_ideals ⟪orderedModelWithDirectedChoice⟫
    {w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set}
    (hTower : ConstructionSaturationCardinals.CardinalTower hM w Q R top D mul e mark H C zero one u K mu kappa B) :
    IdealTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  refine ⟨hTower,?_⟩
  intro history P F hRec hF N m v a W V incoming base a' b U hRow hb hne hU
  have hProbe := hTower.1.1.1
  have hCtx := hProbe.1.1.2.1
  have hData := hProbe.1.1.1
  have hCtxCopy := hCtx
  obtain ⟨hw,hQ,hR,hCoordinates,_,hPrincipal,_,hz,_,_,_,_,_,_,_,_⟩ := hCtxCopy
  have hTop := principal_cut hM hw hQ ((hQ u).mpr ⟨one,one,hCoordinates⟩) hPrincipal
  have hV := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).1
  have hObj := (hV.2.1 kappa hData.2.2.2.1.predecessor_mem
    N m v a W V incoming base hRow).1
  exact ideal_probes hM hChoice hw hQ hR hTop hObj hU hz
    (fun node hPath => hProbe.2 history P F hRec hF N m v a W V incoming base a' b node hRow hb hne hPath)
model_theorem exists_ideal_tower ⟪orderedModelWithDirectedChoice⟫
    ⟪saturationRoundParameters⟫
    (hD : ForcingSupportSize.Small D mu) (hKSmall : ForcingSupportSize.Small K mu) (hOmegaOne : ConstructionSaturationIndex.OmegaOneLe hM w mu) :
    ∃ kappa B, IdealTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationCardinals.exists_cardinal_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_ideals hM hOrder hChoice hTower⟩


project_model coneIdeal {m} (D mul a U) ↔ ConeIdeal
  atom_rules [
    MemberSubset ↦ (Project.Formula.subset (.bound coord[1]) (.bound coord[0]))]
  using [source_encoding, interpretation_rule (Project.Formula.satisfies_subset_iff),
    project_source_rule ConstructionBaseMonoid.divides, ConstructionProbeCones.joinProperty]


def idealProbesF {m : Nat} (K D mul mark a b U : Fin m) : Project.Formula 1 m :=
  project_from IdealProbes {m} (K D mul mark a b U) atom_rules [
    Injection ↦ (ProjectSyntax.encode id (Source.SetLanguage.injection coord[0] coord[2] coord[1])),
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0])))]

certify_project_model idealProbesF {m} (K D mul mark a b U) ↔ IdealProbes
  using [object_iff, source_encoding, source_edge, project_source_rule ForcingSupportSize.injection,
    project_source_rule ForcingDiagramOrder.product, project_source_rule ConstructionBaseMonoid.divides,
    interpretation_rule (ConstructionProbeCones.joinProperty_semantics hM), extensional_eq,
    closure_rule (ConstructionProbeCones.joinProperty_freeClosed)]


def allIdeals {m : Nat} (K history kappa : Fin m) : Project.Formula 1 m :=
  project_from AllIdeals {m} (K history kappa) atom_rules [
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0]))),
    IdealProbes ↦ (model_args% idealProbesF)]

certify_project_model allIdeals {m} (K history kappa) ↔ AllIdeals
  using [ConstructionTowerHistory.row, extensional_eq, coneIdeal, idealProbesF]




end PPAC.Migration.ConstructionIdealProbes
