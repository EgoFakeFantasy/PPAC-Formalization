/- Pinned DiagramOrder.ConeIdeal.countable_cofinal_sequence:169 and
SaturatedMonoids.Saturation.ideal_probes:153. Arbitrary internal ideals,
all internal omega indices and ALL final divisors/elements are retained.
The SAME final Probe family is used; no rescheduling or new monoid backend. -/
import PPAC.Migration.ModelFormulaContract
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

theorem countable_cofinal_sequence (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C U zero a : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : CutCarrier hM w Q R) (hTop : Cut hM w Q top)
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

theorem ideal_probes (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top K D mul e mark H C U zero a b : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : CutCarrier hM w Q R) (hTop : Cut hM w Q top)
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

theorem tower_ideals (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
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
theorem exists_ideal_tower (hM : FirstOrder.Theory.Models M nativeZF)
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
    (hD : ForcingSupportSize.Small D mu) (hKSmall : ForcingSupportSize.Small K mu) (hOmegaOne : ConstructionSaturationIndex.OmegaOneLe hM w mu) :
    ∃ kappa B, IdealTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationCardinals.exists_cardinal_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_ideals hM hOrder hChoice hTower⟩


def coneIdeal {m : Nat} (D mul a U : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.subset (.bound U) (.bound D)) (.conj (.mem (.bound a) (.bound D)) (.conj (.existsE
  (.mem (.bound (0 : Fin (m+1))) (.bound U.succ))) (.conj (.forallE (.imp (.mem (.bound (0 : Fin (m+1)))
  (.bound U.succ)) (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ mul.succ (0 : Fin (m+1))
  a.succ)))) (.conj (.forallE (.forallE (.imp (.mem (.bound (1 : Fin (m+2))) (.bound D.succ.succ)) (.imp
  (.mem (.bound (0 : Fin (m+2))) (.bound U.succ.succ)) (.imp (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides D.succ.succ mul.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)))) (.mem (.bound
  (1 : Fin (m+2))) (.bound U.succ.succ))))))) (.forallE (.forallE (.forallE (.imp (.mem (.bound (2 : Fin
  (m+3))) (.bound U.succ.succ.succ)) (.imp (.mem (.bound (1 : Fin (m+3))) (.bound U.succ.succ.succ)) (.imp
  (.mem (.bound (0 : Fin (m+3))) (.bound D.succ.succ.succ)) (.imp (ConstructionProbeCones.joinProperty
  D.succ.succ.succ mul.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)) (0 : Fin (m+3))) (.mem (.bound (0 :
  Fin (m+3))) (.bound U.succ.succ.succ))))))))))))))

interpret_project_formula coneIdeal {m} (D mul a U) ↔ ConeIdeal
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeCones.joinProperty_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_subset_iff, ConstructionBaseMonoid.divides_semantics (M := M),
    ConstructionProbeCones.joinProperty_semantics hM]


def idealProbesF {m : Nat} (K D mul mark a b U : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection (0 : Fin (m+1)) K.succ D.succ))
  (.conj (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin
  (m+1)).succ.succ (1 : Fin (m+3)) (0 : Fin (m+3)))) (.existsE (.conj (.mem (.bound (0 : Fin (m+4))) (.bound
  D.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product
  mul.succ.succ.succ.succ a.succ.succ.succ.succ mark.succ.succ.succ.succ (0 : Fin (m+4)))) (.conj
  (ProjectSyntax.encode id (ForcingDiagramOrder.product mul.succ.succ.succ.succ (1 : Fin (m+4))
  b.succ.succ.succ.succ (0 : Fin (m+4)))) (.conj (.neg (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides D.succ.succ.succ.succ mul.succ.succ.succ.succ (1 : Fin (m+4))
  a.succ.succ.succ.succ))) (.conj (.forallE (.imp (.mem (.bound (0 : Fin (m+5))) (.bound
  D.succ.succ.succ.succ.succ)) (.iff (.conj (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ (0 : Fin (m+5)) a.succ.succ.succ.succ.succ))
  (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ (0 : Fin (m+5)) (2 : Fin (m+5))))) (.mem (.bound (0 : Fin (m+5))) (.bound
  U.succ.succ.succ.succ.succ))))) (.forallE (.imp (.mem (.bound (0 : Fin (m+5))) (.bound
  D.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ (0 : Fin (m+5)) a.succ.succ.succ.succ.succ)) (.imp
  (.neg (.mem (.bound (0 : Fin (m+5))) (.bound U.succ.succ.succ.succ.succ)))
  (ConstructionProbeCones.joinProperty D.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ (0 : Fin
  (m+5)) (2 : Fin (m+5)) (1 : Fin (m+5)))))))))))))))) (.forallE (.forallE (.forallE (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+1)).succ.succ.succ.succ (3 : Fin (m+5)) (1 :
  Fin (m+5)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+1)).succ.succ.succ.succ
  (2 : Fin (m+5)) (0 : Fin (m+5)))) (.imp (.neg (Project.Formula.extensionalEq (.bound (3 : Fin (m+5)))
  (.bound (2 : Fin (m+5))))) (.existsE (.conj (ProjectSyntax.encode id (ForcingDiagramOrder.product
  mul.succ.succ.succ.succ.succ.succ a.succ.succ.succ.succ.succ.succ mark.succ.succ.succ.succ.succ.succ (0 :
  Fin (m+6)))) (ConstructionProbeCones.joinProperty D.succ.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ.succ (2 : Fin (m+6)) (1 : Fin (m+6)) (0 : Fin (m+6)))))))))))))))

interpret_project_formula idealProbesF {m} (K D mul mark a b U) ↔ IdealProbes
  closed_with [ProjectSyntax.freeClosed, Project.Formula.extensionalEq, ConstructionProbeCones.joinProperty_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.injection_semantics (M := M), ForcingDiagramOrder.product_semantics (M := M),
    ConstructionBaseMonoid.divides_semantics (M := M), ConstructionProbeCones.joinProperty_semantics hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)]


def allIdeals {m : Nat} (K history kappa : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE
  (.forallE (.imp (ConstructionTowerHistory.row
  history.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  kappa.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (10 : Fin (m+11)) (9 : Fin (m+11)) (8 : Fin
  (m+11)) (7 : Fin (m+11)) (6 : Fin (m+11)) (5 : Fin (m+11)) (4 : Fin (m+11)) (3 : Fin (m+11))
  kappa.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) (.imp (.mem (.bound (1 : Fin (m+11)))
  (.bound (10 : Fin (m+11)))) (.imp (.neg (Project.Formula.extensionalEq (.bound (1 : Fin (m+11))) (.bound
  (8 : Fin (m+11))))) (.imp (coneIdeal (10 : Fin (m+11)) (9 : Fin (m+11)) (2 : Fin (m+11)) (0 : Fin (m+11)))
  (idealProbesF K.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ (10 : Fin (m+11)) (9 : Fin (m+11))
  (7 : Fin (m+11)) (2 : Fin (m+11)) (1 : Fin (m+11)) (0 : Fin (m+11))))))))))))))))))

interpret_project_formula allIdeals {m} (K history kappa) ↔ AllIdeals
  closed_with [ConstructionTowerHistory.row_freeClosed, Project.Formula.extensionalEq, coneIdeal_freeClosed,
    idealProbesF_freeClosed]
  interpreted_with [ConstructionTowerHistory.row_semantics hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM), coneIdeal_semantics hM,
    idealProbesF_semantics hM]




end PPAC.Migration.ConstructionIdealProbes
