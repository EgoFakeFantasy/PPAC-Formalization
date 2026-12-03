/- Pinned SaturatedMonoids.Saturation.target_cardinal:198/complement_cardinal:206.
Reuse native Separation, existing actual stage-size bounds and Cantor--Bernstein.
All cardinal witnesses are MODEL-INTERNAL bijection graphs, on the SAME tower. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionSaturationComplement

namespace PPAC.Migration.ConstructionSaturationCardinals
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ForcingSupportSize (Small Injection)
open ConstructionBaseMonoid (Divides)
set_option maxRecDepth 8192

def ComplementSet (N mul mark S : M.Carrier .set) : Prop :=
  ∀ x, (Project.FirstOrderSemantics.reduct M).mem x S ↔
    (Project.FirstOrderSemantics.reduct M).mem x N ∧ ¬ Divides N mul mark x

theorem exists_complement_set (hM : FirstOrder.Theory.Models M nativeZF)
    (N mul mark : M.Carrier .set) : ∃ S, ComplementSet N mul mark S := by
  let schema : Project.UnarySchema 3 := {
    body := .neg (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
      (3 : Fin 4) (2 : Fin 4) (1 : Fin 4) (0 : Fin 4)))
    freeClosed := by simp [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 :=
    { bound := Fin.cases mark (Fin.cases mul (fun _ => N)), free := fun _ => N }
  obtain ⟨S,hS⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env N
  refine ⟨S,fun x => ?_⟩
  simpa only [schema,Project.Formula.satisfies_neg_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionBaseMonoid.divides_semantics (M := M)] using! hS x

def Cardinals (hM : FirstOrder.Theory.Models M nativeZF)
    (N mul mark mu : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) N mu ∧
    ∃ S, ComplementSet N mul mark S ∧
      (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) S mu

theorem cardinals (hM : FirstOrder.Theory.Models M nativeZF)
    {K N mul mark mu : M.Carrier .set}
    (hSmall : Small N mu)
    (hK : (Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) K mu)
    (hComp : ConstructionSaturationComplement.Complement K N mul mark) :
    Cardinals hM N mul mark mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨reverse,hReverse⟩ := Structure.Equinumerous.symm hZF I hK
  obtain ⟨Family,hFamily,hAvoid⟩ := hComp
  have hNative := (ForcingSupportSize.native_injection hM K N Family).mp hFamily
  have hLower := ZF.exists_compositionInjection hZF I hReverse.1 hNative
  have hN := ZF.equinumerous_of_cardinalLessOrEqual hZF I
    ((ForcingSupportSize.native_small hM N mu).mp hSmall) hLower
  obtain ⟨S,hS⟩ := exists_complement_set hM N mul mark
  have hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset S N :=
    fun x hx => ((hS x).mp hx).1
  have hIntoS : Injection K S Family :=
    ⟨⟨hFamily.1.1,fun k x hkx => (hS x).mpr ⟨hFamily.1.2 k x hkx,hAvoid k x hkx⟩⟩,hFamily.2⟩
  have hSmallS := ForcingSupportSize.small_subset hM hSub hSmall
  have hLowerS := ZF.exists_compositionInjection hZF I hReverse.1
    ((ForcingSupportSize.native_injection hM K S Family).mp hIntoS)
  exact ⟨hN,S,hS,ZF.equinumerous_of_cardinalLessOrEqual hZF I
    ((ForcingSupportSize.native_small hM S mu).mp hSmallS) hLowerS⟩

def AllCardinals (hM : FirstOrder.Theory.Models M nativeZF)
    (mu history kappa : M.Carrier .set) : Prop :=
  ∀ N mul e mark H C incoming base,
    Row history kappa N mul e mark H C incoming base kappa → Cardinals hM N mul mark mu

def AllHistoriesCardinals (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu kappa B : M.Carrier .set) : Prop :=
  ∀ history P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history →
    ConstructionTowerTransitions.Matrix B history zero P F → AllCardinals hM mu history kappa

def CardinalTower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  ConstructionSaturationComplement.ComplementTower hM w Q R top D mul e mark H C zero one u K mu kappa B ∧
    ((Project.FirstOrderSemantics.reduct M).Equinumerous (KuratowskiZF.interpretation hM) K mu →
      AllHistoriesCardinals hM w Q R top D mul e mark H C zero one K mu kappa B)

theorem tower_cardinals (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set}
    (hTower : ConstructionSaturationComplement.ComplementTower hM w Q R top D mul e mark H C zero one u K mu kappa B) :
    CardinalTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  refine ⟨hTower,?_⟩
  intro hK history P F hRec hF N m v a W V incoming base hRow
  have hIndex := hTower.1.1.1.1
  have hCtx := hIndex.2.1
  have hData := hIndex.1
  have hSmall := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).2
  exact cardinals hM (hSmall kappa hData.2.2.2.1.predecessor_mem N
    ⟨N,m,v,a,W,V,incoming,base,kappa,hRow,rfl⟩) hK
    (hTower.2 history P F hRec hF N m v a W V incoming base hRow)
theorem exists_cardinal_tower (hM : FirstOrder.Theory.Models M nativeZF)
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
    ∃ kappa B, CardinalTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationComplement.exists_complement_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_cardinals hM hOrder hChoice hTower⟩


def complementSet {m : Nat} (N mul mark S : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound (0 : Fin (m+1))) (.bound S.succ)) (.conj (.mem (.bound (0 : Fin (m+1)))
  (.bound N.succ)) (.neg (ProjectSyntax.encode id (ConstructionBaseMonoid.divides N.succ mul.succ mark.succ
  (0 : Fin (m+1))))))))

interpret_project_formula complementSet {m} (N mul mark S) ↔ ComplementSet
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionBaseMonoid.divides_semantics (M := M)]


def cardinalsF {m : Nat} (N mul mark mu : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.equinumerous PureKuratowskiProject.convention (.bound N) (.bound mu)) (.existsE
  (.conj (complementSet N.succ mul.succ mark.succ (0 : Fin (m+1))) (Project.Formula.equinumerous
  PureKuratowskiProject.convention (.bound (0 : Fin (m+1))) (.bound mu.succ)))))

interpret_project_formula cardinalsF {m} (N mul mark mu) ↔ Cardinals hM
  closed_with [complementSet_freeClosed, Project.Formula.equinumerous]
  interpreted_with [complementSet_semantics hM,
    Project.Formula.satisfies_equinumerous_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)]




end PPAC.Migration.ConstructionSaturationCardinals
