import PPAC.Migration.CheckerSchemaInduction
import PPAC.Migration.CheckerGuardTruth
import PPAC.Migration.CheckerBoundAssignment
import PPAC.Migration.CheckerRelocatedQuery

namespace PPAC.Migration.CheckerSeparation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalQuotientTruth ProgramRequests CheckerProgram
open Internal HenkinRelations
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons
private abbrev pair := PureKuratowskiProject.convention
private def edge {m} (x y s : Fin m) := Project.Formula.orderedPairMem pair (.bound x) (.bound y) (.bound s)
private abbrev up3 {m} (i : Fin m) := i.succ.succ.succ
private abbrev up4 {m} (i : Fin m) := i.succ.succ.succ.succ
private abbrev up5 {m} (i : Fin m) := i.succ.succ.succ.succ.succ
private abbrev up6 {m} (i : Fin m) := i.succ.succ.succ.succ.succ.succ

/-- Read one internal compiler result in the Henkin diagram, at the actual
condition and at every named substitution representing the given assignment. -/
def PhysicalAt (w z E H T : (V).Domain) (g : GroundData (V).Domain) (poset width f j n state : (V).Domain)
    (truth : (V).Domain → Prop) :=
  ∀ p b forced D S out, (V).mem p poset → Reached hM H b →
    CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      w z f j width n forced → HenkinAssignment.Mixed (M := M) w D S width f z b forced out →
    CheckerBoundAssignment.Assigned hM w E width state (CheckerNamedOpening.NamedField (M := M) w b D) →
    CheckerGuardTruth.NamedTable hM w E b S (appendValue p (appendValue (g.params 33) g.params)) →
      ((V).PairMember I b out T ↔ truth p)

/-- An intermediate formula produced by the original forcing compiler has
a truth value at every represented assignment even when it is not itself
the root of a source compilation. -/
def RawAt (w z E H T : (V).Domain) (g : GroundData (V).Domain) (poset width f raw state : (V).Domain)
    (truth : (V).Domain → Prop) :=
  ∀ p b D S out, (V).mem p poset → Reached hM H b → HenkinAssignment.Mixed (M := M) w D S width f z b raw out →
    CheckerBoundAssignment.Assigned hM w E width state (CheckerNamedOpening.NamedField (M := M) w b D) →
    CheckerGuardTruth.NamedTable hM w E b S (appendValue p (appendValue (g.params 33) g.params)) →
    ((V).PairMember I b out T ↔ truth p)

theorem physicalAt_raw {w z E H T g P width f j n state truth} :
    PhysicalAt hM w z E H T g P width f j n state truth ↔ ∀ forced,
      CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        w z f j width n forced → RawAt hM w z E H T g P width f forced state truth :=
  ⟨fun actual forced sub p b D S out hp rs => actual p b forced D S out hp rs sub,
    fun raw p b forced D S out hp rs sub => raw forced sub p b D S out hp rs⟩

/-- All the parameters of an actual separation computation, including the
ambient diagram and the forcing history's product of assignments and conditions. -/
structure PhysicalFrame (A : Type) where
  ground : GroundData A
  w : A
  z : A
  equality : A
  stages : A
  truths : A
  conditions : A
  order : A
  assignments : A
  pairs : A
  free : A
  selected : A

def PhysicalFrame.map {A B} (s : PhysicalFrame A) (r : A → B) : PhysicalFrame B :=
  ⟨s.ground.map r,r s.w,r s.z,r s.equality,r s.stages,r s.truths,r s.conditions,r s.order,
    r s.assignments,r s.pairs,r s.free,r s.selected⟩

private def fieldsAt {m} (w E width state stage D : Fin m) : Project.Formula 1 m :=
  Project.Formula.forallMem (.bound width) (.forallE (.imp (HenkinIndex.index_m w.succ.succ 1 width.succ.succ 0)
    (.forallE (.imp (edge 2 0 (up3 state)) (Project.Formula.existsMem (.bound (up3 w)) (.conj (edge 0 1 (up4 E))
      (.existsE (.conj (ProjectSyntax.encode id (StructuralListFieldSyntax.field (up5 w) (up5 D) 3 0))
        (HenkinAtoms.name_m (up5 w) 1 (up5 stage) 0)))))))))

private theorem fieldsAt_sat {m} (env : Env V m) (w E width state stage D : Fin m) :
    Project.Formula.satisfies env (fieldsAt w E width state stage D) ↔
      CheckerBoundAssignment.Assigned hM (env.bound w) (env.bound E) (env.bound width) (env.bound state)
        (CheckerNamedOpening.NamedField (M := M) (env.bound w) (env.bound stage) (env.bound D)) := by
  simp only [fieldsAt,edge,CheckerBoundAssignment.Assigned,CheckerNamedOpening.NamedField,
    Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    HenkinIndex.index_at hM,Project.Formula.satisfies_orderedPairMem_iff I,HenkinAtoms.name_at hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinAssignment.field_at]
  rfl

private def freeSlot {m} (number : Nat) (w E stage S value : Fin m) : Project.Formula 1 m :=
  Project.Formula.existsMem (.bound w) (.existsE (.conj (HenkinAtoms.name_m w.succ.succ 1 stage.succ.succ 0)
    (.conj (edge 1 value.succ.succ E.succ.succ) (.forallE (.imp
      (ProjectSyntax.encode id (SyntaxNumeralSyntax.numeral number 0))
      (ProjectSyntax.encode id (StructuralListFieldSyntax.field (up3 w) (up3 S) 0 1)))))))

private def freeColumns {k m} (w E stage S : Fin m) (values : Fin k → Fin m) : Project.Formula 1 m :=
  Project.Formula.conjunction (List.ofFn (fun i => freeSlot i.val w E stage S (values i)))

private theorem freeColumns_sat {k m} (env : Env V m) (w E stage S : Fin m) (values : Fin k → Fin m) :
    Project.Formula.satisfies env (freeColumns w E stage S values) ↔
      CheckerGuardTruth.NamedTable hM (env.bound w) (env.bound E) (env.bound stage) (env.bound S) (env.bound ∘ values) := by
  rw [freeColumns,ConstructibleParameters.conjunction_semantics]
  have atSlot (i : Fin k) : Project.Formula.satisfies env (freeSlot i.val w E stage S (values i)) ↔
      ∃ c t, (V).mem c (env.bound w) ∧ HenkinAtoms.NameTerm (M := M) (env.bound w) c (env.bound stage) t ∧
        (V).PairMember I c (env.bound (values i)) (env.bound E) ∧ ∀ j, HenkinAssignment.Num (M := M) i.val j →
          HenkinAssignment.Field (M := M) (env.bound w) (env.bound S) j t := by
    simp only [freeSlot,edge,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_conj_iff,
      HenkinAtoms.name_at hM,Project.Formula.satisfies_orderedPairMem_iff I,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinAssignment.num_at,HenkinAssignment.field_at]
    constructor
    · rintro ⟨c,hc,t,ht,edge',field⟩
      exact ⟨c,t,hc,ht,edge',field⟩
    · rintro ⟨c,t,hc,ht,edge',field⟩
      exact ⟨c,hc,t,ht,edge',field⟩
  constructor
  · intro h i
    exact (atSlot i).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact (atSlot i).mpr (h i)

private theorem freeColumns_closed {k m} (w E stage S : Fin m) (values : Fin k → Fin m) :
    (freeColumns w E stage S values).FreeClosed := by
  have go (fs : List (Project.Formula 1 m)) (all : ∀ f ∈ fs, f.FreeClosed) : (Project.Formula.conjunction fs).FreeClosed := by
    induction fs with
    | nil => simp [Project.Formula.conjunction,Definitional.Formula.FreeClosed]
    | cons f rest ih =>
      cases rest with
      | nil => exact all f (List.mem_singleton.mpr rfl)
      | cons a tail =>
        simpa [Project.Formula.conjunction,Definitional.Formula.FreeClosed] using
          And.intro (all f List.mem_cons_self) (ih (fun t ht => all t (List.mem_cons_of_mem f ht)))
  apply go
  intro φ h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  simp -implicitDefEqProofs [freeSlot,edge,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

private def physicalRow {m} (s : PhysicalFrame (Fin m)) (width n state Y : Fin m) : Project.Formula 1 m :=
  let h := s.map up6
  let values : Fin 42 → Fin (m+6) := appendValue 5 (appendValue (h.ground.params 33) h.ground.params)
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE (
    [.mem (.bound 5) (.bound h.conditions),HenkinRelations.reached_m h.stages 4,
      ProjectSyntax.encode id (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
        ForcingTargetTheory.constructibleNameDomain h.w h.z h.free h.selected (up6 width) (up6 n) 3),
      ProjectSyntax.encode id (SyntaxMixedFormulaJudgmentSyntax.substituted h.w 2 1 (up6 width) h.free h.z 4 3 0),
      fieldsAt h.w h.equality (up6 width) (up6 state) 4 2,freeColumns h.w h.equality 4 1 values].foldr (.imp · ·)
      (.iff (edge 4 0 h.truths) (edge (up6 state) 5 (up6 Y)))))))))

private theorem physicalRow_sat {m} (env : Env V m) (s : PhysicalFrame (Fin m)) (width n state Y : Fin m) :
    Project.Formula.satisfies env (physicalRow s width n state Y) ↔
      let h := s.map env.bound
      PhysicalAt hM h.w h.z h.equality h.stages h.truths h.ground h.conditions (env.bound width) h.free h.selected
        (env.bound n) (env.bound state) (fun p => (V).PairMember I (env.bound state) p (env.bound Y)) := by
  simp only [physicalRow,PhysicalAt,PhysicalFrame.map,List.foldr,edge,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,HenkinRelations.reached_at hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),CheckerRelocatedQuery.compiled_at,
    HenkinAssignment.mixed_at,fieldsAt_sat hM,freeColumns_sat hM,Function.comp_def,appendValue,mapLast]
  rfl

/-- Equality of the actual root row and the physical forcing test for every
admissible assignment and every condition, at a given internal code. -/
def PhysicalAgreement (s : PhysicalFrame (V).Domain) (width n : (V).Domain) :=
  ∀ Y, CheckerQuotient.MatrixHistory hM s.ground s.w s.z width n s.assignments s.conditions s.order Y →
    ∀ state, (V).mem state s.assignments → Eventually I s.w state (s.ground.params 1) →
    (∀ i a, (V).PairMember I i a state → isHS hM s.ground a) →
      PhysicalAt hM s.w s.z s.equality s.stages s.truths s.ground s.conditions width s.free s.selected n state
        (fun p => (V).PairMember I state p Y)

/-- An emitted subexpression can be matched to a typed source formula and
its original forcing rows independently of whether it is itself a compiler root. -/
def RawAgreement (s : PhysicalFrame (V).Domain) (width n raw : (V).Domain) :=
  ∀ Y, CheckerQuotient.MatrixHistory hM s.ground s.w s.z width n s.assignments s.conditions s.order Y →
    ∀ state, (V).mem state s.assignments → Eventually I s.w state (s.ground.params 1) →
    (∀ i a, (V).PairMember I i a state → isHS hM s.ground a) →
      RawAt hM s.w s.z s.equality s.stages s.truths s.ground s.conditions width s.free raw state
        (fun p => (V).PairMember I state p Y)

theorem PhysicalAgreement.raw {s width n} (h : PhysicalAgreement hM s width n) {raw}
    (code : CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      s.w s.z s.free s.selected width n raw) : RawAgreement hM s width n raw :=
  fun Y row state hf tail hs => (physicalAt_raw hM).mp (h Y row state hf tail hs) raw code

theorem PhysicalAgreement.of_raw {s width n}
    (h : ∀ raw, CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      s.w s.z s.free s.selected width n raw → RawAgreement hM s width n raw) : PhysicalAgreement hM s width n :=
  fun Y row state hf tail hs => (physicalAt_raw hM).mpr (fun raw code => h raw code Y row state hf tail hs)

private def agreementAt {m} (s : PhysicalFrame (Fin m)) (width n : Fin m) : Project.Formula 1 m :=
  let h := s.map Fin.succ
  let u := h.map Fin.succ
  .forallE (.imp (CheckerQuotient.matrixAt h.ground h.w h.z width.succ n.succ h.conditions h.order h.pairs 0)
    (Project.Formula.forallMem (.bound h.assignments) (.imp (eventualAt u.w 0 (u.ground.params 1))
      (.imp (.forallE (.forallE (.imp (edge 1 0 2) (hs (Ground.up (Ground.up u.ground)) 0))))
        (physicalRow u width.succ.succ n.succ.succ 0 1)))))

private theorem agreementAt_sat {m} (env : Env V m) (s : PhysicalFrame (Fin m)) (width n : Fin m)
    (product : (V).IsCartesianProduct I (env.bound s.pairs) (env.bound s.assignments) (env.bound s.conditions)) :
    Project.Formula.satisfies env (agreementAt s width n) ↔ PhysicalAgreement hM (s.map env.bound) (env.bound width) (env.bound n) := by
  simp only [agreementAt,PhysicalAgreement,edge,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_orderedPairMem_iff I,atHS hM,
    eventualAt_sat hM,physicalRow_sat hM]
  constructor <;> intro h Y
  · exact fun row => h Y ((CheckerQuotient.matrixAt_sat hM (env.push Y) (Ground.up s.ground) s.w.succ s.z.succ width.succ n.succ
      s.assignments.succ s.conditions.succ s.order.succ s.pairs.succ 0 product).mpr row)
  · exact fun row => h Y ((CheckerQuotient.matrixAt_sat hM (env.push Y) (Ground.up s.ground) s.w.succ s.z.succ width.succ n.succ
      s.assignments.succ s.conditions.succ s.order.succ s.pairs.succ 0 product).mp row)

private def badPhysical {m} (s : PhysicalFrame (Fin m)) : Project.UnarySchema m :=
  let h := s.map (fun i => i.succ.succ)
  {body := .existsE (.conj (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode h.w 1 0 h.z)) (agreementAt h 0 1).neg)
   freeClosed := by
     simp -implicitDefEqProofs [agreementAt,physicalRow,fieldsAt,edge,freeColumns_closed,HenkinRelations.reached_m,HenkinTrajectory.label_m,
       Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]}

/-- The least failing matrix is chosen inside the very omega supporting both
compilers. Its induction hypothesis includes every width, row and assignment. -/
theorem physical_induction (s : PhysicalFrame (V).Domain)
    (product : (V).IsCartesianProduct I s.pairs s.assignments s.conditions)
    (step : ∀ width n, HenkinRebase.Typed (M := M) s.w width s.z n →
      (∀ x, (V).mem x n → ∀ b, HenkinRebase.Typed (M := M) s.w b s.z x → PhysicalAgreement hM s b x) →
      PhysicalAgreement hM s width n) : ∀ width n, HenkinRebase.Typed (M := M) s.w width s.z n → PhysicalAgreement hM s width n := by
  let vals : Fin 14 → (V).Domain := s.ground.carrier ::: s.ground.relation ::: s.ground.filter ::: s.w ::: s.z ::: s.equality :::
    s.stages ::: s.truths ::: s.conditions ::: s.order ::: s.assignments ::: s.pairs ::: s.free ::: s.selected ::: Fin.elim0
  let env : Env V 54 := ⟨Fin.addCases (motive := fun _ => (V).Domain) s.ground.params vals,fun _ => s.w⟩
  let k (i : Fin 14) : Fin 54 := i.natAdd 40
  let f : PhysicalFrame (Fin 54) := ⟨⟨k 0,k 1,k 2,fun i => i.castAdd 14⟩,k 3,k 4,k 5,k 6,k 7,k 8,k 9,k 10,k 11,k 12,k 13⟩
  have coords : f.map env.bound = s := by
    simp only [PhysicalFrame.map,GroundData.map,f,env,k,vals,Fin.addCases_left,Fin.addCases_right]
    rfl
  have dom : (V).IsCartesianProduct I (env.bound f.pairs) (env.bound f.assignments) (env.bound f.conditions) := by
    change (V).IsCartesianProduct I (f.map env.bound).pairs (f.map env.bound).assignments (f.map env.bound).conditions
    rwa [coords]
  obtain ⟨bad,eqn⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) (badPhysical f) env s.w
  have decode (n) : (V).mem n bad ↔ (V).mem n s.w ∧ ∃ width, HenkinRebase.Typed (M := M) s.w width s.z n ∧
      ¬ PhysicalAgreement hM s width n := by
    refine (eqn n).trans (and_congr Iff.rfl ?_)
    simp only [badPhysical,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinRebase.typed_at,Project.Formula.satisfies_neg_iff]
    apply exists_congr
    intro b
    have read := agreementAt_sat hM ((env.push n).push b) (f.map (fun i => i.succ.succ)) 0 1 dom
    rw [read]
    change (HenkinRebase.Typed (M := M) (f.map env.bound).w b (f.map env.bound).z n ∧
      ¬ PhysicalAgreement hM (f.map env.bound) b n) ↔ _
    rw [coords]
  intro width n typed
  apply Classical.byContradiction
  intro absent
  obtain ⟨i,hi,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))
    ⟨n,(decode n).mpr ⟨(HenkinRebase.natural_fields hM typed).2,width,typed,absent⟩⟩
  obtain ⟨_,b,ty,failed⟩ := (decode i).mp hi
  apply failed (step b i ty ?_)
  intro x small a tx
  exact Classical.byContradiction fun no => minimal x ((decode x).mpr ⟨(HenkinRebase.natural_fields hM tx).2,a,tx,no⟩) small

end PPAC.Migration.CheckerSeparation
