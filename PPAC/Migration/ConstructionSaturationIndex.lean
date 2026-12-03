/- Pinned CompleteRounds.RoundOrdinal / OuterIndex / countable_bounded.
Construct internal omega1 = Hartogs(omega), use the EXISTING donor successor
regularity and native successor, and consume the original omega1<=mu bound.
No external countability, inaccessible, GCH or rebuilt cardinal backend. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ExistingSuccessorRegularity
import PPAC.Migration.ConstructionSaturationIterationValidity
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

namespace PPAC.Migration.ConstructionSaturationIndex
ppac_model M in_universe u
open ForcingSupportSize (Small)
set_option maxRecDepth 8192

abbrev Hartogs (hM : FirstOrder.Theory.Models M nativeZF) (w kappa : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) kappa w

def OmegaOneLe (hM : FirstOrder.Theory.Models M nativeZF) (w mu : M.Carrier .set) : Prop :=
  ∃ kappa, (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) kappa w ∧ Small kappa mu

def Data (hM : FirstOrder.Theory.Models M nativeZF) (w mu kappa B : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) kappa w ∧
  (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa ∧
  (Project.FirstOrderSemantics.reduct M).mem w kappa ∧
  (Project.FirstOrderSemantics.reduct M).SuccessorOf B kappa ∧
  (Project.FirstOrderSemantics.reduct M).IsOrdinal B ∧ Small kappa mu ∧ Small B mu

theorem hartogs_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w a b : M.Carrier .set}
    (ha : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) a w)
    (hb : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) b w) : a = b := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hKP := ZF.modelsKP hZF
  rcases Structure.IsOrdinal.trichotomy hZF.1 ha.1 hb.1 (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP a b) with he | hlt | hgt
  · exact hZF.1.eq_of_same_members a b he
  · exact False.elim (ha.not_cardinalLessOrEqual hKP ((hb.2 a ha.1).mp hlt))
  · exact False.elim (hb.not_cardinalLessOrEqual hKP ((ha.2 b hb.1).mp hgt))

theorem exists_omega_one (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) :
    ∃ kappa, (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) kappa w ∧
      (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) kappa ∧
      (Project.FirstOrderSemantics.reduct M).mem w kappa := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨kappa,hKappa⟩ := ExistingOrdinalEnumeration.exists_hartogsNumber_kernel hZF I w
  have hWC := ExistingCardinalBounds.omega_cardinal_l I hZF hw
  obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF I w
  have hWI : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal I w w := ⟨hWC,id,hId.1⟩
  exact ⟨kappa,hKappa,ExistingSuccessorRegularity.hartogs_regular_l I
    (ConstructionDirectedCardinality.models_zfc hM hChoice) hw hWI hKappa,
    (hKappa.2 w hWC.1).mpr ⟨id,hId.1⟩⟩

/-- The existing infinite two-set union bound handles the one added top.
The actual singleton/constant function and successor equations are retained. -/
theorem successor_small (hM : FirstOrder.Theory.Models M nativeZF)
    {w mu kappa B : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hKappa : Small kappa mu)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B kappa) : Small B mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  have hWC := ExistingCardinalBounds.omega_cardinal_l I hZF hw
  have hMuLimit := ZF.infiniteCardinal_isLimitOrdinal hZF I hw hWC hmu
  obtain ⟨z,_,hzw⟩ := hw.1.1
  have hzmu := hw.subset_limitOrdinal hZF hMuLimit z hzw
  obtain ⟨single,hSingle⟩ := KP.exists_singleton (ZF.modelsKP hZF) kappa
  obtain ⟨f,hf,_⟩ := ZF.exists_constantFunction hZF I (source := single) hzmu
  have hSingleSmall : (Project.FirstOrderSemantics.reduct M).CardinalLessOrEqual I single mu := by
    refine ⟨f,hf,?_⟩
    intro a b v ha hb
    exact ((hSingle a).mp (hf.input_mem_of_pairMember ha)).trans
      ((hSingle b).mp (hf.input_mem_of_pairMember hb)).symm
  have hUnion : (Project.FirstOrderSemantics.reduct M).IsUnionOfTwo B kappa single := by
    intro x
    constructor
    · intro hx
      rcases (hB x).mp hx with hx | he
      · exact Or.inl hx
      · exact Or.inr ((hSingle x).mpr (hZF.1.eq_of_same_members x kappa he))
    · rintro (hx | hx)
      · exact (hB x).mpr (Or.inl hx)
      · have eq := (hSingle x).mp hx
        subst x
        exact hB.predecessor_mem
  exact (ForcingSupportSize.native_small hM B mu).mpr
    (ExistingCardinalBounds.infinite_union_two_l I hZF hw hmu
      ((ForcingSupportSize.native_small hM kappa mu).mp hKappa) hSingleSmall hUnion)

theorem exists_index (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w mu : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hBound : OmegaOneLe hM w mu) : ∃ kappa B, Data hM w mu kappa B := by
  obtain ⟨kappa,hKappa,hReg,hwk⟩ := exists_omega_one hM hChoice hw
  obtain ⟨given,hGiven,hGivenSmall⟩ := hBound
  have eq := hartogs_unique hM hGiven hKappa
  subst given
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨B,hB⟩ := KP.exists_successor (ZF.modelsKP hZF) kappa
  exact ⟨kappa,B,hKappa,hReg,hwk,hB,KP.successor_isOrdinal (ZF.modelsKP hZF) hKappa.1 hB,
    hGivenSmall,successor_small hM hw hmu hGivenSmall hB⟩

/-- The actual concrete omega1+1 tower; retain its SAME recursive history,
all 12 tables, full weighted/base diagram, bounds and adjacent round trace. -/
def Tower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  Data hM w mu kappa B ∧
  ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B ∧
  ∃ history Domains Muls Units Marks Heights Costs Incoming Origins Times E P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history ∧
    ConstructionTowerValidity.Valid hM w Q R top D mul e mark H C B history ∧
    ConstructionTowerCardinality.AllSmall B history mu ∧
    ConstructionTowerHistory.Charts B history Domains Muls Units Marks Heights Costs Incoming Origins Times ∧
    ForcingConditionGraphs.IdentityGraph B Times ∧ ConstructionTowerTransitions.Order B E ∧
    ConstructionTowerTransitions.Matrix B history zero P F ∧
    ConstructionTowerDiagram.Data hM w Q R top D mul e mark H C B E Domains F Muls Units Marks Heights Costs Origins ∧
    (∀ i j, (Project.FirstOrderSemantics.reduct M).mem i B →
      (Project.FirstOrderSemantics.reduct M).mem j B →
      (Project.FirstOrderSemantics.reduct M).SuccessorOf j i →
      ∃ raw, ConstructionSaturationIterationValidity.SelectedAt hM w Q R top zero one K mu history F i j raw)

theorem exists_tower (hM : FirstOrder.Theory.Models M nativeZF)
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
    (hD : Small D mu) (hKSmall : Small K mu) (hOmegaOne : OmegaOneLe hM w mu) :
    ∃ kappa B, Tower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hData⟩ := exists_index hM hChoice hw hmu hOmegaOne
  have hCtx : ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B :=
    ⟨hw,hQ,hR,hCoordinates,hone,hTop,hObj,hz,hzw,hK,hmu,hpow,hD,hKSmall,hData.2.2.2.2.1,hData.2.2.2.2.2.2⟩
  exact ⟨kappa,B,hData,hCtx,ConstructionSaturationIterationValidity.exists_tower hM hOrder hChoice hCtx⟩

def hartogs {m : Nat} (w kappa : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.isOrdinal (.bound kappa)) (.forallE (.imp (Project.Formula.isOrdinal (.bound (0 :
  Fin (m+1)))) (.iff (.mem (.bound (0 : Fin (m+1))) (.bound kappa.succ)) (ProjectSyntax.encode id
  (ForcingSupportSize.small (0 : Fin (m+1)) w.succ))))))

interpret_project_formula hartogs {m} (w kappa) ↔ Hartogs hM
  closed_with [ProjectSyntax.freeClosed, Project.Formula.isOrdinal]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), Structure.IsHartogsNumber,
    Project.Formula.satisfies_isOrdinal_iff, ForcingSupportSize.small_semantics (M := M),
    ForcingSupportSize.native_small hM]


def regular {m : Nat} (kappa : Fin m) : Project.Formula 1 m :=
  Project.Formula.isRegularCardinal PureKuratowskiProject.convention (.bound kappa)

theorem regular_freeClosed {m : Nat} (kappa : Fin m) :
    (regular kappa).FreeClosed := by
  simp -implicitDefEqProofs [regular, Project.Formula.isRegularCardinal,
    Project.Formula.isCofinality, Project.Formula.hasCofinalOrdinalSequence,
    Project.Formula.isCofinalOrdinalSequence, Definitional.Formula.FreeClosed,
    Project.Formula.isCardinal_freeClosed, Project.Formula.isLimitOrdinal_freeClosed,
    Project.Formula.isIncreasingOrdinalSequence_freeClosed,
    Project.Formula.isOrdinalSequenceLimit_freeClosed,
    Project.Formula.forallMem, Project.Formula.orderedPairMem_freeClosed,
    Project.Formula.extensionalEq]

theorem regular_semantics (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m) (kappa : Fin m) :
    Project.Formula.satisfies env (regular kappa) ↔
      (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) (env.bound kappa) := by
  exact Project.Formula.satisfies_isRegularCardinal_iff (KuratowskiZF.interpretation hM)
    (ModelTransfer.extensionality hM) env (.bound kappa)

def omegaOneLe {m : Nat} (w mu : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (hartogs w.succ (0 : Fin (m+1))) (ProjectSyntax.encode id (ForcingSupportSize.small (0 :
  Fin (m+1)) mu.succ))))

interpret_project_formula omegaOneLe {m} (w mu) ↔ OmegaOneLe hM
  closed_with [ProjectSyntax.freeClosed, hartogs_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), hartogs_semantics hM,
    ForcingSupportSize.small_semantics (M := M)]


def data {m : Nat} (w mu kappa B : Fin m) : Project.Formula 1 m :=
  (.conj (hartogs w kappa) (.conj (regular kappa) (.conj (.mem (.bound w) (.bound kappa)) (.conj
  (Project.Formula.isSuccessor (.bound B) (.bound kappa)) (.conj (Project.Formula.isOrdinal (.bound B))
  (.conj (ProjectSyntax.encode id (ForcingSupportSize.small kappa mu)) (ProjectSyntax.encode id
  (ForcingSupportSize.small B mu))))))))

interpret_project_formula data {m} (w mu kappa B) ↔ Data hM
  closed_with [ProjectSyntax.freeClosed, hartogs_freeClosed, regular_freeClosed, Project.Formula.isSuccessor,
    Project.Formula.isOrdinal]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), hartogs_semantics hM,
    regular_semantics hM, Project.Formula.satisfies_isSuccessor_iff, Project.Formula.satisfies_isOrdinal_iff,
    ForcingSupportSize.small_semantics (M := M)]



end PPAC.Migration.ConstructionSaturationIndex
