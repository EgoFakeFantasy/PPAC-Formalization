/- Pinned Construction/MonoidBase.Base: Multiplicative internal omega.
Reuse native ordinal addition and native definable function graphs. This is
only the algebraic part of Base.object; its real height/cost margin is not
assumed or claimed here. Every quantifier ranges over the internal model. -/
import PPAC.Migration.DefinableBinaryOperation
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ForcingDiagramPoset
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.Ord.Arithmetic.Algebra
import YesMetaZFC.SetTheory.Ord.Arithmetic.Identity
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

namespace PPAC.Migration.ConstructionBaseMonoid
ppac_model M in_universe u
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
set_option maxRecDepth 8192

/-- Graph of addition on all internal naturals, including nonstandard ones. -/
def AdditionGraph (hM : FirstOrder.Theory.Models M nativeZF) (w mul : M.Carrier .set) : Prop :=
  ∀ x y z, Product mul x y z ↔
    (Project.FirstOrderSemantics.reduct M).mem x w ∧
    (Project.FirstOrderSemantics.reduct M).mem y w ∧
    (Project.FirstOrderSemantics.reduct M).IsOrdinalAddition (KuratowskiZF.interpretation hM) z x y

def sumPair : Project.BinarySchema 1 where
  body := .existsE (.existsE (.conj (.mem (.bound 1) (.bound 4))
    (.conj (.mem (.bound 0) (.bound 4))
      (.conj (PureKuratowskiProject.code (.bound 3) (.bound 1) (.bound 0))
        (Project.Formula.isOrdinalAddition PureKuratowskiProject.convention (.bound 2) (.bound 1) (.bound 0))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, PureKuratowskiProject.code]

theorem sumPair_semantics (hM : FirstOrder.Theory.Models M nativeZF)
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1) (p z : M.Carrier .set) :
    sumPair.denote env p z ↔ ∃ x, (Project.FirstOrderSemantics.reduct M).mem x (env.bound 0) ∧
      ∃ y, (Project.FirstOrderSemantics.reduct M).mem y (env.bound 0) ∧ PureKuratowski.Code M p x y ∧
        (Project.FirstOrderSemantics.reduct M).IsOrdinalAddition (KuratowskiZF.interpretation hM) z x y := by
  simp only [sumPair, Project.BinarySchema.denote, Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_mem_iff,
    KuratowskiZF.code_correct hM, Project.Formula.satisfies_isOrdinalAddition_iff
      (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM), Project.Term.eval_bound]
  change (∃ x y, _ ∧ _ ∧ _ ∧ _) ↔ _
  exact ⟨fun ⟨x,y,hx,hy,hp,hz⟩ => ⟨x,hx,y,hy,hp,hz⟩,
    fun ⟨x,hx,y,hy,hp,hz⟩ => ⟨x,y,hx,hy,hp,hz⟩⟩

theorem addition_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w x y a b : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y w)
    (ha : (Project.FirstOrderSemantics.reduct M).IsOrdinalAddition (KuratowskiZF.interpretation hM) a x y)
    (hb : (Project.FirstOrderSemantics.reduct M).IsOrdinalAddition (KuratowskiZF.interpretation hM) b x y) : a = b := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨s,_,hs⟩ := ZF.ordinalAddition_existsUnique hZF (KuratowskiZF.interpretation hM) x
    (hw.members_areOrdinals hZF y hy)
  exact (hs a ha).trans (hs b hb).symm

/-- Construct the internal addition graph together with its actual Cartesian domain and function certificate. -/
model_theorem addition_with_graph ⟪modelOmega⟫ : ∃ mul pairs, AdditionGraph hM w mul ∧
      (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) pairs w w ∧
      (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) mul pairs w := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  obtain ⟨pairs,hpairs⟩ := ZF.exists_cartesianProduct hZF I w w
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 :=
    { bound := fun _ => w, free := fun _ => w }
  let value (x y z : M.Carrier .set) := (Project.FirstOrderSemantics.reduct M).mem x w ∧
    (Project.FirstOrderSemantics.reduct M).mem y w ∧ (Project.FirstOrderSemantics.reduct M).IsOrdinalAddition I z x y
  obtain ⟨mul,hMap,hg⟩ := DefinableOperation.binary_graph hM sumPair env (R := value)
    (fun p z => (sumPair_semantics hM env p z).trans ⟨fun ⟨x,hx,y,hy,c,h⟩ => ⟨x,y,c,hx,hy,h⟩,
      fun ⟨x,y,c,hx,hy,h⟩ => ⟨x,hx,y,hy,c,h⟩⟩)
    (fun p => (hpairs p).trans ⟨fun ⟨x,hx,y,hy,c⟩ => ⟨x,y,hx,hy,c⟩,
      fun ⟨x,y,hx,hy,c⟩ => ⟨x,hx,y,hy,c⟩⟩) (fun x y hx hy => by
      obtain ⟨z,hz,_⟩ := ZF.ordinalAddition_existsUnique hZF I x (hw.members_areOrdinals hZF y hy)
      exact ⟨z,hx,hy,hz⟩) (fun _ _ _ _ ha hb => addition_unique hM hw ha.2.1 ha.2.2 hb.2.2)
    (fun _ _ _ h => ⟨h.1,h.2.1,ZF.ordinalAddition_mem_omega hZF I hw h.1 h.2.1 h.2.2⟩)
  exact ⟨mul,pairs,hg,hpairs,(ForcingSupportSize.native_mapsTo hM pairs w mul).mp hMap⟩

model_theorem exists_additionGraph ⟪modelOmega⟫ : ∃ mul, AdditionGraph hM w mul := by
  obtain ⟨mul,_,hg,_,_⟩ := addition_with_graph hM hw
  exact ⟨mul,hg⟩

theorem leftCancelMonoid (hM : FirstOrder.Theory.Models M nativeZF)
    {w mul zero : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hg : AdditionGraph hM w mul) (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w) : LeftCancelMonoid w mul zero := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  have ord := hw.members_areOrdinals hZF
  have closed : ∀ {x y z}, Product mul x y z → (Project.FirstOrderSemantics.reduct M).mem z w := by
    intro x y z h
    obtain ⟨hx,hy,ha⟩ := (hg x y z).mp h
    exact ZF.ordinalAddition_mem_omega hZF I hw hx hy ha
  refine ⟨⟨hzw,?_⟩,?_,?_⟩
  · intro x hx y
    constructor
    · constructor
      · intro h
        exact ZF.ordinalAddition_empty_left hZF I hz x (ord x hx) y ((hg zero x y).mp h).2.2
      · intro heq
        subst y
        obtain ⟨s,hs,_⟩ := ZF.ordinalAddition_existsUnique hZF I zero (ord x hx)
        have he := ZF.ordinalAddition_empty_left hZF I hz x (ord x hx) s hs
        exact (hg zero x x).mpr ⟨hzw,hx,he ▸ hs⟩
    · exact (hg x zero y).trans ⟨fun h => (ZF.ordinalAddition_zero_iff hZF I hz).mp h.2.2,
        fun h => ⟨hx,hzw,(ZF.ordinalAddition_zero_iff hZF I hz).mpr h⟩⟩
  · intro x hx
    refine ⟨?_,?_,?_⟩
    · intro y hy
      obtain ⟨z,hz,_⟩ := ZF.ordinalAddition_existsUnique hZF I x (ord y hy)
      exact ⟨z,ZF.ordinalAddition_mem_omega hZF I hw hx hy hz,(hg x y z).mpr ⟨hx,hy,hz⟩⟩
    · intro y a b hy ha hb
      exact addition_unique hM hw hy ((hg x y a).mp ha).2.2 ((hg x y b).mp hb).2.2
    · intro a b z ha hb hxa hxb
      exact ZF.ordinalAddition_right_injective hZF I (ord x hx) (ord a ha) (ord b hb)
        ((hg x a z).mp hxa).2.2 ((hg x b z).mp hxb).2.2
  · intro a b c ab bc z ha hb hc hab hbc
    have hab' := ((hg a b ab).mp hab).2.2
    have hbc' := ((hg b c bc).mp hbc).2.2
    constructor
    · intro hz
      obtain ⟨s,hs,_⟩ := ZF.ordinalAddition_existsUnique hZF I a (ord bc (closed hbc))
      have he := ZF.ordinalAddition_assoc hZF I (ord a ha) (ord b hb) (ord c hc) hab' hbc' hs
        ((hg ab c z).mp hz).2.2
      exact (hg a bc z).mpr ⟨ha,closed hbc,he ▸ hs⟩
    · intro hz
      obtain ⟨s,hs,_⟩ := ZF.ordinalAddition_existsUnique hZF I ab (ord c hc)
      have he := ZF.ordinalAddition_assoc hZF I (ord a ha) (ord b hb) (ord c hc) hab' hbc'
        ((hg a bc z).mp hz).2.2 hs
      exact (hg ab c z).mpr ⟨closed hab,hc,he.symm ▸ hs⟩

theorem conical (hM : FirstOrder.Theory.Models M nativeZF)
    {w mul zero : M.Carrier .set} (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hg : AdditionGraph hM w mul) (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero) :
    Conical w mul zero := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  intro x y hx hy h
  have hs := ((hg x y zero).mp h).2.2
  constructor
  · exact (ZF.ordinalAddition_left_eq_or_mem hZF I (hw.members_areOrdinals hZF y hy) hs).resolve_right (hz x)
  · exact (ZF.ordinalAddition_right_eq_or_mem hZF I (hw.members_areOrdinals hZF x hx)
      (hw.members_areOrdinals hZF y hy) hs).resolve_right (hz y)

/-- The source left-divisibility order, distinct from the order on diagrams. -/
def Divides (w mul x y : M.Carrier .set) : Prop :=
  ∃ z, (Project.FirstOrderSemantics.reduct M).mem z w ∧ Product mul x z y

source_model divides {m} (w mul x y) ↔ Divides in_model M at_env env
  using [ForcingDiagramOrder.product_semantics (M := M)]

/-- Literal Base.le_iff: internal natural addition gives the usual ordinal order. -/
model_theorem le_iff (hM : FirstOrder.Theory.Models M nativeZF) {w mul x y : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hg : AdditionGraph hM w mul)
    ⟪twoOmegaMembers⟫ :
    Divides w mul x y ↔ x = y ∨ (Project.FirstOrderSemantics.reduct M).mem x y := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let I := KuratowskiZF.interpretation hM
  have ord := hw.members_areOrdinals hZF
  constructor
  · rintro ⟨z,hz,hprod⟩
    exact ZF.ordinalAddition_left_eq_or_mem hZF I (ord z hz) ((hg x z y).mp hprod).2.2
  · intro h
    rcases h with he | hxy
    · subst y
      obtain ⟨zero,hz,hzw⟩ := hw.1.1
      exact ⟨zero,hzw,(hg x zero x).mpr ⟨hx,hzw,(ZF.ordinalAddition_zero_iff hZF I hz).mpr rfl⟩⟩
    · obtain ⟨z,hz,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder hZF I (ord x hx) (ord y hy) hxy
      have hzw : (Project.FirstOrderSemantics.reduct M).mem z w := by
        rcases ZF.ordinalAddition_right_eq_or_mem hZF I (ord x hx) hz.right_isOrdinal hz with he | hzy
        · exact he ▸ hy
        · exact hw.transitive hZF y hy z hzy
      exact ⟨z,hzw,(hg x z y).mpr ⟨hx,hzw,hz⟩⟩

/-- Pair least upper bounds; the base has these even without a given upper bound. -/
def Joins (w mul : M.Carrier .set) : Prop :=
  ∀ x y, (Project.FirstOrderSemantics.reduct M).mem x w →
    (Project.FirstOrderSemantics.reduct M).mem y w → ∃ j,
      (Project.FirstOrderSemantics.reduct M).mem j w ∧ ∀ z,
        (Project.FirstOrderSemantics.reduct M).mem z w →
          ((Divides w mul x z ∧ Divides w mul y z) ↔ Divides w mul j z)

theorem joins (hM : FirstOrder.Theory.Models M nativeZF) {w mul : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hg : AdditionGraph hM w mul) : Joins w mul := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have ord := hw.members_areOrdinals hZF
  intro x y hx hy
  have cases_order : (x = y ∨ (Project.FirstOrderSemantics.reduct M).mem x y) ∨
      (y = x ∨ (Project.FirstOrderSemantics.reduct M).mem y x) := by
    rcases SetTheory.Structure.IsOrdinal.trichotomy hZF.1 (ord x hx) (ord y hy)
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) x y) with he | hxy | hyx
    · exact Or.inl (Or.inl (hZF.1.eq_of_same_members x y he))
    · exact Or.inl (Or.inr hxy)
    · exact Or.inr (Or.inr hyx)
  rcases cases_order with hxy | hyx
  · refine ⟨y,hy,fun z hz => ?_⟩
    rw [le_iff hM hw hg hx hz,le_iff hM hw hg hy hz]
    exact ⟨And.right,fun hyz => ⟨ZF.eqOrMem_trans (ord z hz) hxy hyz,hyz⟩⟩
  · refine ⟨x,hx,fun z hz => ?_⟩
    rw [le_iff hM hw hg hx hz,le_iff hM hw hg hy hz]
    exact ⟨And.left,fun hxz => ⟨hxz,ZF.eqOrMem_trans (ord z hz) hyx hxz⟩⟩

/-- Exact internal encoding of the source base multiplication table. -/
def graph {m : Nat} (w mul : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.forallE (.iff
    (ProjectSyntax.encode id (ForcingDiagramOrder.product mul.succ.succ.succ (2 : Fin (m+3)) 1 0))
    (.conj (.mem (.bound 2) (.bound w.succ.succ.succ))
      (.conj (.mem (.bound 1) (.bound w.succ.succ.succ))
        (Project.Formula.isOrdinalAddition PureKuratowskiProject.convention (.bound 0) (.bound 2) (.bound 1)))))))

model_theorem exists_base ⟪modelOmega⟫ :
    ∃ mul zero one, AdditionGraph hM w mul ∧
      (∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero) ∧
      (Project.FirstOrderSemantics.reduct M).SuccessorOf one zero ∧
      LeftCancelMonoid w mul zero ∧ Conical w mul zero ∧
      (Project.FirstOrderSemantics.reduct M).mem one w ∧ one ≠ zero ∧ Joins w mul := by
  obtain ⟨mul,hg⟩ := exists_additionGraph hM hw
  obtain ⟨zero,hz,hzw⟩ := hw.1.1
  obtain ⟨one,hone,how⟩ := hw.1.2 zero hzw
  refine ⟨mul,zero,one,hg,hz,hone,leftCancelMonoid hM hw hg hz hzw,conical hM hw hg hz,how,?_,joins hM hw hg⟩
  intro he
  have hm := (hone zero).mpr (Or.inr (fun _ => Iff.rfl))
  exact hz zero (he ▸ hm)

end PPAC.Migration.ConstructionBaseMonoid
