import PPAC.Migration.CheckerGuardTruth
import PPAC.Migration.CheckerNamedOpening
import PPAC.Migration.HenkinNameList

namespace PPAC.Migration.CheckerUnaryQuery
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinAtoms HenkinAssignment PPAC.Migration.Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

structure Frame (A : Type) where
  w : A
  z : A
  one : A
  stages : A
  truths : A
  names : A
  parent : A
  ground : A
  member : A

def Frame.map {A B} (s : Frame A) (r : A → B) : Frame B :=
  ⟨r s.w,r s.z,r s.one,r s.stages,r s.truths,r s.names,r s.parent,r s.ground,r s.member⟩

/-- Only the name at position zero is read by a one-variable query. -/
def Query (s : Frame (V).Domain) (raw a b q : (V).Domain) :=
  HenkinRelations.Reached hM s.stages b ∧ ∃ D S t, Mixed (M := M) s.w D S s.one s.z s.z b raw q ∧
    Field (M := M) s.w D s.z t ∧ NameTerm (M := M) s.w a b t

def Accepted (s : Frame (V).Domain) (raw x : (V).Domain) :=
  ∃ b q, Query hM s raw x b q ∧ (V).PairMember I b q s.truths

def Stable (s : Frame (V).Domain) (raw : (V).Domain) := ∀ x, (V).mem x s.parent → ∀ a, (V).mem a s.w →
  ∀ b q, (V).PairMember I a x s.names → Query hM s raw a b q → ((V).PairMember I b q s.truths ↔ Accepted hM s raw x)

def Cuts (s : Frame (V).Domain) (raw : (V).Domain) := ∀ U, (V).mem U s.ground → ∃ C, (V).mem C s.ground ∧
  ∀ y, (V).mem y s.ground → ((V).PairMember I y C s.member ↔ (V).PairMember I y U s.member ∧ Accepted hM s raw y)

def Coded (s : Frame (V).Domain) (raw : (V).Domain) :=
  HenkinRebase.Typed (M := M) s.w s.one s.z raw ∧ Stable hM s raw ∧ Cuts hM s raw

private abbrev up2 {n} (i : Fin n) := i.succ.succ
private abbrev up3 {n} (i : Fin n) := i.succ.succ.succ
private abbrev up4 {n} (i : Fin n) := i.succ.succ.succ.succ

private def edge {n} (i j g : Fin n) := Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound i) (.bound j) (.bound g)

@[simp] private theorem edge_closed {n} (i j g : Fin n) : (edge i j g).FreeClosed :=
  Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl

private def queryAt {n} (s : Frame (Fin n)) (raw a b q : Fin n) : Project.Formula 1 n :=
  let h := s.map up3
  .conj (HenkinRelations.reached_m s.stages b) (.existsE (.existsE (.existsE (.conj
    (ProjectSyntax.encode id (SyntaxMixedFormulaJudgmentSyntax.substituted h.w 2 1 h.one h.z h.z (up3 b) (up3 raw) (up3 q)))
    (.conj (ProjectSyntax.encode id (StructuralListFieldSyntax.field h.w 2 h.z 0)) (HenkinAtoms.name_m h.w (up3 a) (up3 b) 0))))))

@[simp] private theorem queryClosed {n} (s : Frame (Fin n)) (raw a b q : Fin n) : (queryAt s raw a b q).FreeClosed := by
  simp -implicitDefEqProofs [queryAt,HenkinRelations.reached_m,HenkinTrajectory.label_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

private theorem query_at {n} (v : Env V n) (s : Frame (Fin n)) (raw a b q : Fin n) :
    Project.Formula.satisfies v (queryAt s raw a b q) ↔ Query hM (s.map v.bound) (v.bound raw) (v.bound a) (v.bound b) (v.bound q) := by
  simp only [queryAt,Query,Frame.map,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_exists_iff,HenkinRelations.reached_at hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinAssignment.mixed_at,HenkinAssignment.field_at,HenkinAtoms.name_at hM]
  rfl

def acceptedAt {n} (s : Frame (Fin n)) (raw x : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.conj (queryAt (s.map up2) (up2 raw) (up2 x) 1 0) (edge 1 0 (up2 s.truths))))

@[simp] theorem acceptedClosed {n} (s : Frame (Fin n)) (raw x : Fin n) : (acceptedAt s raw x).FreeClosed := by
  simp -implicitDefEqProofs [acceptedAt,Definitional.Formula.FreeClosed]

theorem accepted_at {n} (v : Env V n) (s : Frame (Fin n)) (raw x : Fin n) :
    Project.Formula.satisfies v (acceptedAt s raw x) ↔ Accepted hM (s.map v.bound) (v.bound raw) (v.bound x) := by
  simp only [acceptedAt,Accepted,edge,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,query_at hM,
    Project.Formula.satisfies_orderedPairMem_iff I]
  rfl

private def stableAt {n} (s : Frame (Fin n)) (raw : Fin n) : Project.Formula 1 n :=
  let h := s.map up4
  Project.Formula.forallMem (.bound s.parent) (Project.Formula.forallMem (.bound s.w.succ) (.forallE (.forallE
    (.imp (edge 2 3 h.names) (.imp (queryAt h (up4 raw) 2 1 0) (.iff (edge 1 0 h.truths) (acceptedAt h (up4 raw) 3)))))))

private def cutsAt {n} (s : Frame (Fin n)) (raw : Fin n) : Project.Formula 1 n :=
  let h := s.map up3
  Project.Formula.forallMem (.bound s.ground) (Project.Formula.existsMem (.bound s.ground.succ)
    (Project.Formula.forallMem (.bound (up2 s.ground)) (.iff (edge 0 1 h.member) (.conj (edge 0 2 h.member) (acceptedAt h (up3 raw) 0)))))

def codedAt {n} (s : Frame (Fin n)) (raw : Fin n) : Project.Formula 1 n :=
  .conj (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode s.w raw s.one s.z)) (.conj (stableAt s raw) (cutsAt s raw))

@[simp] theorem codedClosed {n} (s : Frame (Fin n)) (raw : Fin n) : (codedAt s raw).FreeClosed := by
  simp -implicitDefEqProofs [codedAt,stableAt,cutsAt,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

theorem coded_at {n} (v : Env V n) (s : Frame (Fin n)) (raw : Fin n) :
    Project.Formula.satisfies v (codedAt s raw) ↔ Coded hM (s.map v.bound) (v.bound raw) := by
  simp only [codedAt,stableAt,cutsAt,Coded,Stable,Cuts,Frame.map,edge,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_orderedPairMem_iff I,
    query_at hM,accepted_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),HenkinRebase.typed_at]
  rfl

theorem Query.direct {s : Frame (V).Domain} {raw a b q} (h : Query hM s raw a b q) :
    CheckerNamedOpening.Direct (M := M) s.w s.z s.one s.z b raw q (fun i c => i = s.z ∧ c = a) (fun _ _ => False) := by
  obtain ⟨_,D,S,t,mix,field,name⟩ := h
  refine ⟨D,S,mix,?_,fun _ _ _ _ h => h.elim⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩
  exact ⟨t,field,name⟩

theorem of_direct {s : Frame (V).Domain} {raw a b q} (aW : (V).mem a s.w) (zero : (V).mem s.z s.one)
    (reach : HenkinRelations.Reached hM s.stages b)
    (h : CheckerNamedOpening.Direct (M := M) s.w s.z s.one s.z b raw q (fun i c => i = s.z ∧ c = a) (fun _ _ => False)) :
    Query hM s raw a b q := by
  obtain ⟨D,S,mix,col,_⟩ := h
  obtain ⟨t,field,name⟩ := col s.z zero a aW ⟨rfl,rfl⟩
  exact ⟨reach,D,S,t,mix,field,name⟩

theorem exists_query (s : Frame (V).Domain) {F P X R B base seed raw x}
    (d : HenkinCongruence.Data hM s.w s.z F s.stages P s.truths X s.names R)
    (quot : HenkinQuotient.Presentation hM X s.names R s.parent B) (qf : HenkinTrajectory.QuotedFalse (M := M) s.w F)
    (initial : (V).PairMember I s.z base s.stages) (label : HenkinTrajectory.Label (M := M) base s.z s.z seed)
    (n₁ : Num (M := M) 1 s.one) (typed : HenkinRebase.Typed (M := M) s.w s.one s.z raw) (inside : (V).mem x s.parent) :
    ∃ b q, Query hM s raw x b q := by
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => s.w) 0 d.omega
  have xw := ((d.names x).mp ((quot.names x).mp inside).1).1
  obtain ⟨b,succ,bw⟩ := hw.1.2 x xw
  obtain ⟨t,nt⟩ := HenkinAtoms.name_exists hM d.omega bw succ.predecessor_mem
  have tt := HenkinAtoms.name_typed hM d.omega d.zero_mem bw xw nt
  obtain ⟨D,bd,fields⟩ := HenkinAssignment.arguments hM d.omega d.zero_mem bw n₁ (fun _ : Fin 1 => t) (fun _ => tt)
  obtain ⟨S,free,_⟩ := HenkinAssignment.arguments hM d.omega d.zero_mem bw (show Num (M := M) 0 s.z from d.zero) Fin.elim0 (fun i => i.elim0)
  obtain ⟨q,mix,_⟩ := HenkinInstantiation.output hM d.omega bd free typed
  exact ⟨b,q,HenkinGroundTruth.all_scopes hM d qf initial label b bw,D,S,t,mix,fields 0 s.z d.zero,nt⟩

end PPAC.Migration.CheckerUnaryQuery
