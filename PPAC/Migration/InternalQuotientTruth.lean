import PPAC.Migration.ProgramRequests

namespace PPAC.Migration.InternalQuotientTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Project SymmetricQuotient InternalForcingTable ProgramRequests
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
universe u
variable {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct N
local notation "I" => KuratowskiZF.interpretation hN
private abbrev conv := PureKuratowskiProject.convention

structure Data (A : Type u) where
  ground : GroundData A
  w : A
  P : A
  R : A
  assignments : A
  pairs : A
  Q : A
  membership : A
  classAssignments : A
  program : A
  len : A
  forceHistory : A
  truthHistory : A

def Data.map {A B} (t : Data A) (f : A → B) : Data B :=
  ⟨t.ground.map f,f t.w,f t.P,f t.R,f t.assignments,f t.pairs,f t.Q,f t.membership,
    f t.classAssignments,f t.program,f t.len,f t.forceHistory,f t.truthHistory⟩

def Data.frame {n} (t : Data (Fin n)) : Frame n := ⟨t.ground,t.P,t.R,t.program⟩

def RawAtom (g : GroundData (V).Domain) (eq : Bool) (a b p : (V).Domain) :=
  inGround hN g (appendValue p (appendValue b (appendValue a g.params))) (atomicBody eq)

def AtomicDown (g : GroundData (V).Domain) (P R : (V).Domain) (eq : Bool) :=
  ∀ a, (V).mem a g.carrier → ∀ b, (V).mem b g.carrier → ∀ p, (V).mem p P → ∀ q, (V).mem q P →
    (V).PairMember I q p R → RawAtom hN g eq a b p → RawAtom hN g eq a b q

def AtomicEquations (g : GroundData (V).Domain) (B : (V).Domain) :=
  ∀ a, (V).mem a g.carrier → isHS hN g a → ∀ b, (V).mem b g.carrier → isHS hN g b → ∀ C D,
    isClass hN g a C → isClass hN g b D →
      (C = D ↔ meetsAtom hN g true a b) ∧ ((V).PairMember I C D B ↔ meetsAtom hN g false a b)

/-- Membership in the chosen quotient and atomic truth for its actual names. -/
structure NamedQuotient (g : GroundData (V).Domain) (Q B : (V).Domain) : Prop where
  carrier : ∀ C, (V).mem C Q ↔ ∃ a, (V).mem a g.carrier ∧ isHS hN g a ∧ isClass hN g a C
  classes : ∀ a, ∃ C, isClass hN g a C
  atoms : AtomicEquations hN g B

theorem down_on_core (g : GroundData (V).Domain) (inside : ∀ i, (V).mem (g.params i) g.carrier)
    (gf : FirstOrder.Theory.Models (codedGround hN g ⟨g.params 1,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core gf (groundParameters g inside))
    {P R} (poset : Poset hN g P R) (eq : Bool) : AtomicDown hN g P R eq := by
  intro a ha b hb p hp q hq qp holds
  let a' : {z // (V).mem z g.carrier} := ⟨a,ha⟩
  let b' : {z // (V).mem z g.carrier} := ⟨b,hb⟩
  have pp := (poset.1 p).mp hp
  have qq := (poset.1 q).mp hq
  let p' : {z // (V).mem z g.carrier} := ⟨p,pp.1⟩
  let q' : {z // (V).mem z g.carrier} := ⟨q,qq.1⟩
  have le := (below_correct hN g inside q' p').mp (((poset.2 q p).mp qp).2.2)
  have pre := core_preorder gf _ core
  have src := (atomic_on_name hN g inside eq a' b' p').mp holds
  apply (atomic_on_name hN g inside eq a' b' q').mpr
  cases eq
  · exact ForcingAtomicBasic.mem_mono gf pre qq.2 le src
  · exact ForcingAtomicBasic.eq_mono gf pre qq.2 le src

theorem poset_preorder {g : GroundData (V).Domain} {P R}
    (inside : ∀ i, (V).mem (g.params i) g.carrier)
    (groundZF : FirstOrder.Theory.Models (codedGround hN g ⟨g.params 1,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core groundZF (groundParameters g inside)) (poset : Poset hN g P R) :
    GenericThrough.IsPre I P R := by
  have pre := pre_of_core hN g inside groundZF core
  exact
    ⟨fun p hp => (poset.2 p p).mpr ⟨hp,hp,pre.1 p ((poset.1 p).mp hp)⟩,
      fun p q r hp hq hr pq qr => (poset.2 p r).mpr ⟨hp,hr,pre.2 p q r ((poset.1 p).mp hp)
        ((poset.1 q).mp hq) ((poset.1 r).mp hr) (((poset.2 p q).mp pq).2.2) (((poset.2 q r).mp qr).2.2)⟩⟩

structure ModelData (d : Data (V).Domain) : Prop where
  subset : (V).MemberSubset d.P d.ground.carrier
  down : ∀ eq, AtomicDown hN d.ground d.P d.R eq
  atoms : AtomicEquations hN d.ground d.membership
  pre : GenericThrough.IsPre I d.P d.R
  filter : GenericThrough.GroundFilter I d.ground.carrier d.P d.R d.ground.relation (d.ground.params 1) d.ground.filter
  omega : (V).IsOmega d.w
  nameSpace : (V).IsFunctionSpace I d.assignments d.w d.ground.carrier
  pairSpace : (V).IsCartesianProduct I d.pairs d.assignments d.P
  valueSpace : (V).IsFunctionSpace I d.classAssignments d.w d.Q
  carrier : ∀ C, (V).mem C d.Q ↔ hasRep hN d.ground C

  program : SetTheory.Internal.Sfm_d I d.w d.len d.program
  forcing : History hN d.ground d.P d.R d.program d.pairs d.len d.forceHistory
  truth : SetTheory.Internal.Seval_d I d.Q d.membership d.classAssignments d.program d.len d.truthHistory

private def ReadLaw (d : Data (V).Domain) := ∀ {r c i j f p}, (V).mem f d.assignments → (V).mem p d.P →
  (V).PairMember I r c d.program → ∀ k : Fin 4, SetTheory.Internal.Sop_d I k.val c i j →
    (ForcesRow hN d.forceHistory r f p ↔ RowClause hN d.ground d.P d.R d.forceHistory f p i j k.val)

private theorem readLaw {n} (env : Env V n) (s : Data (Fin n)) (m : ModelData hN (s.map env.bound)) :
    ReadLaw hN (s.map env.bound) := by
  intro r c i j f p hf hp rc k op
  exact row_equation hN env s.frame s.pairs m.program ((history_eq hN env s.frame s.pairs _ _).mpr m.forcing)
    m.pairSpace hf hp rc k op

/-- The equation at each decoded instruction, with the name assignment fixed. -/
def ReadsAt (g : GroundData (V).Domain) (P R F H f : (V).Domain) :=
  ∀ {r c i j p}, (V).mem p P → (V).PairMember I r c F → ∀ k : Fin 4, SetTheory.Internal.Sop_d I k.val c i j →
    (ForcesRow hN H r f p ↔ RowClause hN g P R H f p i j k.val)

theorem history_mono {g : GroundData (V).Domain} {w len F H P R f r p q}
    (pre : GenericThrough.IsPre I P R) (down : ∀ eq, AtomicDown hN g P R eq)
    (program : SetTheory.Internal.Sfm_d I w len F) (read : ReadsAt hN g P R F H f)
    (fn : (V).IsSetFunctionFromTo I f w g.carrier) (hr : (V).mem r len)
    (hp : (V).mem p P) (hq : (V).mem q P) (qp : (V).PairMember I q p R)
    (holds : ForcesRow hN H r f p) : ForcesRow hN H r f q := by
  have atom {i j} (eq : Bool) (good : AtomValue hN g eq f p i j) : AtomValue hN g eq f q i j := by
    obtain ⟨a,b,ia,jb,hit⟩ := good
    exact ⟨a,b,ia,jb,down eq a (fn.output_mem_of_pairMember ia) b (fn.output_mem_of_pairMember jb) p hp q hq qp hit⟩
  obtain ⟨c,rc⟩ := (program.2.1.2.2 r).mp hr
  rcases program.2.2 r c rc with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩
  · exact (read hq rc 0 op).mpr (atom false ((read hp rc 0 op).mp holds))
  · exact (read hq rc 1 op).mpr (atom true ((read hp rc 1 op).mp holds))
  · exact (read hq rc 2 op).mpr (fun a ha aq => (read hp rc 2 op).mp holds a ha (pre.2 a q p ha hq hp aq qp))
  · exact (read hq rc 3 op).mpr (fun a ha aq => (read hp rc 3 op).mp holds a ha (pre.2 a q p ha hq hp aq qp))

private theorem row_mono {d : Data (V).Domain} (m : ModelData hN d) (read : ReadLaw hN d)
    {r f p q} (hr : (V).mem r d.len) (hf : (V).mem f d.assignments)
    (hp : (V).mem p d.P) (hq : (V).mem q d.P) (qp : (V).PairMember I q p d.R)
    (holds : ForcesRow hN d.forceHistory r f p) : ForcesRow hN d.forceHistory r f q :=
  history_mono hN m.pre m.down m.program (fun hp rc k op => read hf hp rc k op)
    ((m.nameSpace f).mp hf) hr hp hq qp holds

def Hit (d : Data (V).Domain) (r f : (V).Domain) := ∃ p, (V).mem p d.ground.filter ∧ ForcesRow hN d.forceHistory r f p

def RowAgreement (d : Data (V).Domain) (r : (V).Domain) := ∀ f, (V).mem f d.assignments →
  Eventually I d.w f (d.ground.params 1) → ∀ t, (V).mem t d.classAssignments → AssignmentReps hN d.ground f t →
    (SetTheory.Internal.Ssat_d I d.Q d.membership d.classAssignments d.program d.len r t ↔ Hit hN d r f)

private def covered (d : Data (V).Domain) := ∀ r c f, (V).PairMember I r c d.program →
  (V).mem f d.assignments → Eventually I d.w f (d.ground.params 1) →
  Decides I d.P d.R d.ground.filter (fun p => LocalQuery hN d.ground d.forceHistory f p c)

private theorem at_nor {d : Data (V).Domain} {c i j f p}
    (tag : SetTheory.Internal.Sop_d I 2 c i j) : LocalQuery hN d.ground d.forceHistory f p c ↔
      ForcesRow hN d.forceHistory i f p ∨ ForcesRow hN d.forceHistory j f p := by
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)
  constructor
  · rintro ⟨a,b,⟨op,h⟩ | ⟨op,_⟩⟩
    · obtain ⟨_,rfl,rfl⟩ := SetTheory.Internal.sop_injective_l I kp op tag
      exact h
    · obtain ⟨bad,_,_⟩ := SetTheory.Internal.sop_injective_l I kp op tag
      cases bad
  · exact fun h => ⟨i,j,Or.inl ⟨tag,h⟩⟩

private theorem at_ex {d : Data (V).Domain} {c i j f p}
    (tag : SetTheory.Internal.Sop_d I 3 c i j) : LocalQuery hN d.ground d.forceHistory f p c ↔
      Witness hN d.ground d.forceHistory f p i j := by
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)
  constructor
  · rintro ⟨a,b,⟨op,_⟩ | ⟨op,h⟩⟩
    · obtain ⟨bad,_,_⟩ := SetTheory.Internal.sop_injective_l I kp op tag
      cases bad
    · obtain ⟨_,rfl,rfl⟩ := SetTheory.Internal.sop_injective_l I kp op tag
      exact h
  · exact fun h => ⟨i,j,Or.inr ⟨tag,h⟩⟩


private theorem atom_hit {d : Data (V).Domain} (m : ModelData hN d) {r f i j a b} (hf : (V).mem f d.assignments)
    (ia : (V).PairMember I i a f) (jb : (V).PairMember I j b f) (eq : Bool)
    (equation : ∀ p, (V).mem p d.P → (ForcesRow hN d.forceHistory r f p ↔ AtomValue hN d.ground eq f p i j)) :
    meetsAtom hN d.ground eq a b ↔ Hit hN d r f := by
  constructor
  · rintro ⟨p,hp,_,good⟩
    exact ⟨p,hp,(equation p (m.filter.2.1 p hp)).mpr ⟨a,b,ia,jb,good⟩⟩
  · rintro ⟨p,hp,hit⟩
    have cond := m.filter.2.1 p hp
    obtain ⟨x,y,ix,jy,good⟩ := (equation p cond).mp hit
    have func := ((m.nameSpace f).mp hf).1
    obtain rfl := func.2 i x a ix ia
    obtain rfl := func.2 j y b jy jb
    exact ⟨p,hp,m.subset p cond,good⟩

private theorem atom_agreement {d : Data (V).Domain} (m : ModelData hN d) (read : ReadLaw hN d)
    {r c i j} (rc : (V).PairMember I r c d.program) (hi : (V).mem i d.w) (hj : (V).mem j d.w)
    (eq : Bool) (op : SetTheory.Internal.Sop_d I (if eq then 1 else 0) c i j) : RowAgreement hN d r := by
  intro f hf _ t ht reps
  obtain ⟨a,ha,ia⟩ := ((m.nameSpace f).mp hf).2.2 i hi
  obtain ⟨b,hb,jb⟩ := ((m.nameSpace f).mp hf).2.2 j hj
  obtain ⟨A,_,iA⟩ := ((m.valueSpace t).mp ht).2.2 i hi
  obtain ⟨B,_,jB⟩ := ((m.valueSpace t).mp ht).2.2 j hj

  have aRep := reps i a A ia iA
  have bRep := reps j b B jb jB
  have atoms := m.atoms a ha aRep.1 b hb bRep.1 A B aRep.2 bRep.2
  have zf := ModelTransfer.project_models_iff.mp hN
  cases eq
  · exact (SetTheory.Internal.ssat_rel_l I zf m.program m.truth rc op m.valueSpace ht iA jB).trans
      (atoms.2.trans (atom_hit hN m hf ia jb false (fun _ hp => read hf hp rc 0 op)))
  · exact (SetTheory.Internal.ssat_eq_l I zf m.program m.truth rc op m.valueSpace ht iA jB).trans
      (atoms.1.trans (atom_hit hN m hf ia jb true (fun _ hp => read hf hp rc 1 op)))

private theorem nor_agreement {d : Data (V).Domain} (m : ModelData hN d) (read : ReadLaw hN d) (meet : covered hN d)
    {r c i j} (rc : (V).PairMember I r c d.program) (op : SetTheory.Internal.Sop_d I 2 c i j)
    (hi : (V).mem i d.len) (hj : (V).mem j d.len) (left : RowAgreement hN d i) (right : RowAgreement hN d j) :
    RowAgreement hN d r := by
  intro f hf finite t ht reps
  apply (SetTheory.Internal.ssat_nor_l I (ModelTransfer.project_models_iff.mp hN) m.program m.truth rc op ht).trans
  rw [left f hf finite t ht reps,right f hf finite t ht reps]
  constructor
  · intro neither
    obtain ⟨p,hp,yes|no⟩ := meet r c f rc hf finite
    · rcases (at_nor hN (d := d) op).mp yes with l|b
      · exact False.elim (neither (.inl ⟨p,hp,l⟩))
      · exact False.elim (neither (.inr ⟨p,hp,b⟩))
    · exact ⟨p,hp,(read hf (m.filter.2.1 p hp) rc 2 op).mpr
        (fun q hq qp either => no q hq qp ((at_nor hN (d := d) op).mpr either))⟩
  · rintro ⟨p,hp,neg⟩ (⟨q,hq,l⟩ | ⟨q,hq,b⟩)
    · obtain ⟨s,hs,sp,sq⟩ := m.filter.2.2.2.1 p hp q hq
      exact (read hf (m.filter.2.1 p hp) rc 2 op).mp neg s (m.filter.2.1 s hs) sp
        (.inl (row_mono hN m read hi hf (m.filter.2.1 q hq) (m.filter.2.1 s hs) sq l))
    · obtain ⟨s,hs,sp,sq⟩ := m.filter.2.2.2.1 p hp q hq
      exact (read hf (m.filter.2.1 p hp) rc 2 op).mp neg s (m.filter.2.1 s hs) sp
        (.inr (row_mono hN m read hj hf (m.filter.2.1 q hq) (m.filter.2.1 s hs) sq b))

private theorem ex_agreement {d : Data (V).Domain} (m : ModelData hN d) (read : ReadLaw hN d) (meet : covered hN d)
    (classes : ∀ a, ∃ A, isClass hN d.ground a A) {r c i j} (rc : (V).PairMember I r c d.program)
    (op : SetTheory.Internal.Sop_d I 3 c i j) (hi : (V).mem i d.w) (hj : (V).mem j d.len)
    (child : RowAgreement hN d j) : RowAgreement hN d r := by
  intro f hf finite t ht reps
  have zf := ModelTransfer.project_models_iff.mp hN
  have nameFunc := (m.nameSpace f).mp hf
  have classFunc := (m.valueSpace t).mp ht
  apply (SetTheory.Internal.ssat_exists_l I zf m.program m.truth rc op ht).trans
  constructor
  · rintro ⟨A,t',hA,tc,yes⟩
    obtain ⟨a,ha,hs,rep⟩ := (m.carrier A).mp hA
    obtain ⟨f',nu,func⟩ := SetTheory.Internal.senv_update_exists_l I zf nameFunc hi ha
    have inSpace := (m.nameSpace f').mpr func
    have tail := eventually_update I zf m.omega hi finite nu
    obtain ⟨p,hp,good⟩ := (child f' inSpace tail t' ((m.valueSpace t').mpr (tc.function_l I classFunc hi hA))
      (update_reps hN d.ground reps hs rep nu tc)).mp yes
    have pp := m.filter.2.1 p hp
    refine ⟨p,hp,(read hf pp rc 3 op).mpr ?_⟩
    exact fun q hq qp => ⟨q,hq,m.pre.1 q hq,a,ha,hs,f',nu,row_mono hN m read hj inSpace pp hq qp good⟩
  · rintro ⟨p,hp,forces⟩
    obtain ⟨q,hq,yes|no⟩ := meet r c f rc hf finite
    · obtain ⟨a,ha,hs,f',nu,good⟩ := (at_ex hN (d := d) op).mp yes
      obtain ⟨A,rep⟩ := classes a
      have hA := (m.carrier A).mpr ⟨a,ha,hs,rep⟩
      obtain ⟨t',tc,func⟩ := SetTheory.Internal.senv_update_exists_l I zf classFunc hi hA
      have tail := eventually_update I zf m.omega hi finite nu
      exact ⟨A,t',hA,tc,(child f' ((m.nameSpace f').mpr (nu.function_l I nameFunc hi ha)) tail t'
        ((m.valueSpace t').mpr func) (update_reps hN d.ground reps hs rep nu tc)).mpr ⟨q,hq,good⟩⟩
    · obtain ⟨s,hs,sp,sq⟩ := m.filter.2.2.2.1 p hp q hq
      obtain ⟨z,hz,zs,wit⟩ := (read hf (m.filter.2.1 p hp) rc 3 op).mp forces s (m.filter.2.1 s hs) sp
      exact False.elim (no z hz (m.pre.2 z s q hz (m.filter.2.1 s hs) (m.filter.2.1 q hq) zs sq)
        ((at_ex hN (d := d) op).mpr wit))


def pairedAt {n} (g : Ground n) (f t : Fin n) : Project.Formula 1 n :=
  .forallE (.forallE (.forallE (.imp (Project.Formula.orderedPairMem conv (.bound 2) (.bound 1) (.bound f.succ.succ.succ))
    (.imp (Project.Formula.orderedPairMem conv (.bound 2) .newest (.bound t.succ.succ.succ))
      (.conj (hs g.up.up.up 1) (classAt g.up.up.up 1 0))))))
derive_free_closed pairedAt

theorem pairedAt_sat {n} (env : Env V n) (g : Ground n) (f t : Fin n) :
    Project.Formula.satisfies env (pairedAt g f t) ↔ AssignmentReps hN (g.map env.bound) (env.bound f) (env.bound t) := by
  simp only [pairedAt,AssignmentReps,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_orderedPairMem_iff I,atHS hN,atClass hN]
  rfl

def Data.up {n} (s : Data (Fin n)) : Data (Fin (n+1)) := s.map Fin.succ

private def agreeAt {n} (s : Data (Fin n)) (r : Fin n) : Project.Formula 1 n :=
  let t := s.up.up
  Project.Formula.forallMem (.bound s.assignments) (.imp (eventualAt s.up.w 0 (s.up.ground.params 1))
    (Project.Formula.forallMem (.bound s.up.classAssignments) (.imp (pairedAt t.ground 1 0)
      (.iff (SetTheory.Internal.ssat_m (𝒞 := conv) (.bound t.Q) (.bound t.membership) (.bound t.classAssignments)
        (.bound t.program) (.bound t.len) (.bound r.succ.succ) .newest)
        (Project.Formula.existsMem (.bound t.ground.filter) (previous t.up.forceHistory r.succ.succ.succ 2 0))))))
derive_free_closed agreeAt

private theorem agreeAt_sat {n} (env : Env V n) (s : Data (Fin n)) (r : Fin n) :
    Project.Formula.satisfies env (agreeAt s r) ↔ RowAgreement hN (s.map env.bound) (env.bound r) := by
  simp only [agreeAt,RowAgreement,Hit,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_existsMem_iff,pairedAt_sat hN,
    eventualAt_sat hN,previous_sat hN,SetTheory.Internal.ssat_sat_l I (ModelTransfer.extensionality hN)]
  rfl

/-- Internal least-counterexample induction, including nonstandard rows.
The bad-row set is formed by Separation on a specific object formula. -/
theorem uniform_truth {n} (env : Env V n) (s : Data (Fin n)) (m : ModelData hN (s.map env.bound))
    (meet : covered hN (s.map env.bound)) :
    ∀ r, (V).mem r (env.bound s.len) → RowAgreement hN (s.map env.bound) r := by
  let d := s.map env.bound
  have read : ReadLaw hN d := readLaw hN env s m
  have classes (a : (V).Domain) := makeClass hN s.ground env a
  have localStep (r : (V).Domain) (hr : (V).mem r d.len)
      (ih : ∀ j, (V).mem j r → RowAgreement hN d j) : RowAgreement hN d r := by
    obtain ⟨c,rc⟩ := (m.program.2.1.2.2 r).mp hr
    have tr := m.program.2.1.1.transitive r hr
    rcases m.program.2.2 r c rc with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
    · exact atom_agreement hN m read rc hi hj false op
    · exact atom_agreement hN m read rc hi hj true op
    · exact nor_agreement hN m read meet rc op (tr i hi) (tr j hj) (ih i hi) (ih j hj)
    · exact ex_agreement hN m read meet classes rc op hi (tr j hj) (ih j hj)
  let bad : UnarySchema n := {body := (agreeAt s.up 0).neg}
  have zf := ModelTransfer.project_models_iff.mp hN
  obtain ⟨B,sep⟩ := ZF.separation_exists_d zf bad env d.len
  have test r : (V).mem r B ↔ (V).mem r d.len ∧ ¬RowAgreement hN d r := by
    refine (sep r).trans (and_congr Iff.rfl ?_)
    exact (Project.Formula.satisfies_neg_iff ..).trans (not_congr (agreeAt_sat hN (env.push r) s.up 0))
  intro r hr
  apply Classical.byContradiction
  intro fails
  obtain ⟨k,hk,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨r,(test r).mpr ⟨hr,fails⟩⟩
  obtain ⟨within,negative⟩ := (test k).mp hk
  apply negative (localStep k within ?_)
  intro j before
  apply Classical.byContradiction
  intro wrong
  exact minimal j ((test j).mpr ⟨m.program.2.1.1.transitive k within j before,wrong⟩) before


private theorem data_slots (d : Data (V).Domain) :
    ∃ (s : Data (Fin 55)) (env : Env V 55), s.map env.bound = d := by
  let values : Fin 15 → (V).Domain :=
    Fin.cases d.ground.carrier (Fin.cases d.ground.relation (Fin.cases d.ground.filter (Fin.cases d.w (Fin.cases d.P (Fin.cases d.R (Fin.cases d.assignments (Fin.cases d.pairs (Fin.cases d.Q (Fin.cases d.membership (Fin.cases d.classAssignments (Fin.cases d.program (Fin.cases d.len (Fin.cases d.forceHistory (Fin.cases d.truthHistory (Fin.elim0)))))))))))))))
  let env : Env V 55 := ⟨Fin.addCases (motive := fun _ => (V).Domain) d.ground.params values,fun _ => d.w⟩
  let atSlot (i : Fin 15) : Fin 55 := i.natAdd 40
  let s : Data (Fin 55) := ⟨⟨atSlot 0,atSlot 1,atSlot 2,fun i => i.castAdd 15⟩,
    atSlot 3,atSlot 4,atSlot 5,atSlot 6,atSlot 7,atSlot 8,atSlot 9,atSlot 10,atSlot 11,atSlot 12,atSlot 13,atSlot 14⟩
  refine ⟨s,env,?_⟩
  simp only [Data.map,s,env,atSlot,GroundData.map,Fin.addCases_left,Fin.addCases_right]
  rfl

/-- Apply the same object-language induction to arbitrary data values. -/
theorem model_truth {d : Data (V).Domain} (m : ModelData hN d)
    (decides : ∀ r c f, (V).PairMember I r c d.program → (V).mem f d.assignments →
      Eventually I d.w f (d.ground.params 1) →
      Decides I d.P d.R d.ground.filter (fun p => LocalQuery hN d.ground d.forceHistory f p c)) :
    ∀ r, (V).mem r d.len → RowAgreement hN d r := by
  obtain ⟨s,env,rfl⟩ := data_slots (N := N) d
  exact uniform_truth hN env s m decides


def AllCodes (g : GroundData (V).Domain) (w P R E pairs c T : (V).Domain) :=
  ∀ a len F r, SetTheory.Internal.Sformula_d I w a len F r → ∃ H, History hN g P R F pairs len H ∧
    (∀ K, History hN g P R F pairs len K → K = H) ∧
    ∀ f, (V).mem f E → Eventually I w f (g.params 1) → ∀ t, (V).mem t T → AssignmentReps hN g f t →
      (SetTheory.Internal.Satisfies_d I w c a t ↔ ∃ p, (V).mem p g.filter ∧ ForcesRow hN H r f p)

private theorem below_empty_condition {A : FirstOrder.Structure.{0,0,0,u} ℒ} (z : FirstOrder.Theory.Models A nativeZF)
    (v : Fin 40 → A.Carrier .set) (core : ForcingConcreteSystem.Core z v) (p : A.Carrier .set) :
    ForcingMapConditions.MapRel (M := A) systemOrder v p (v 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := core
  exact (ForcingProductSymmetry.orderFormula_semantics (M := A) v (ForcingConcreteSystem.forcingRho 0) 18 p (v 1)).mpr (Or.inl empty)

/-- The original quotient construction through a prescribed condition, on the
same poset and assignment space. Its forcing histories can therefore be
compared at that condition for every internally coded formula. -/
theorem model_through_condition {n} (env : Env V n) (g : Ground n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (groundZF : FirstOrder.Theory.Models (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core groundZF (groundParameters (g.map env.bound) inside))
    {w J X B₀ : (V).Domain} (hw : (V).IsOmega w)
    (index : (V).IsSetInjectionFromTo I J X w) (inc : (V).MemberSubset (env.bound g.carrier) X)
    (edge : ∀ a, (V).mem a (env.bound g.carrier) → ∀ b, (V).mem b (env.bound g.carrier) →
      ((V).PairMember I a b (env.bound g.relation) ↔ (V).PairMember I a b B₀))
    {P R E pairs : (V).Domain} (poset : Poset hN (g.map env.bound) P R)
    (es : (V).IsFunctionSpace I E w (env.bound g.carrier)) (ps : (V).IsCartesianProduct I pairs E P)
    (base : (V).Domain) (start : (V).mem base P) :
    ∃ G Q B c T f₀ t₀, let d := (g.up.useFilter 0).map (env.push G).bound
      (V).mem base G ∧ GenericThrough.GroundFilter I X P R B₀ (d.params 1) G ∧ Poset hN d P R ∧ GenericThrough.GroundFilter I d.carrier P R d.relation (d.params 1) G ∧
      (V).IsFunctionSpace I E w d.carrier ∧ (V).IsCartesianProduct I pairs E P ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T w Q ∧
      (V).mem f₀ E ∧ Eventually I w f₀ (d.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hN d f₀ t₀ ∧
      NamedQuotient hN d Q B ∧
      (Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct
          (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩))) →
        ConstructionDirectedCardinality.Choice (M := codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) →
        ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
          groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      AllCodes hN d w P R E pairs c T := by
  let zf := ModelTransfer.project_models_iff.mp hN
  let ground := g.map env.bound
  have order := poset_preorder hN inside groundZF core poset
  have top := (poset.1 (ground.params 1)).mpr ⟨inside 1,core_top groundZF _ core⟩
  let ρ := (((env.push P).push R).push w).push pairs
  let s : Frame (n+4) := ⟨g.up.up.up.up,3,2,0⟩
  have sub : (V).MemberSubset P ground.carrier := fun p hp => ((poset.1 p).mp hp).1
  obtain ⟨G,through,dec⟩ := actual_program_generic_over hN ρ s 1 0 (B := B₀) hw index inc sub order start
  let v := groundParameters ground inside
  have le : below hN ground base (ground.params 1) :=
    (below_correct hN ground inside ⟨base,sub base start⟩ (v 1)).mpr
      (below_empty_condition groundZF v core ⟨base,sub base start⟩)
  have parentFilter : GenericThrough.GroundFilter I X P R B₀ (ground.params 1) G :=
    ⟨through.2.2.1 base through.1 _ top ((poset.2 base _).mpr ⟨start,top,le⟩),through.2⟩
  have filter := restrict_ground_filter hN inc sub edge parentFilter
  let g' := g.up.useFilter 0
  let η := env.push G
  let d := g'.map η.bound
  let root := groundParameters d inside 1
  have name := (hs_correct hN d inside root).mpr (core_has_name groundZF _ core)
  obtain ⟨Q,B,c,model,carrier,edges⟩ := build hN g' η ⟨root.val,root.property,name⟩
  obtain ⟨T,ts⟩ := ZF.exists_functionSpace zf I w Q
  obtain ⟨A,rep⟩ := makeClass hN g' η root.val
  have hA := (carrier A).mpr ⟨root.val,root.property,name,rep⟩
  obtain ⟨f₀,ff,fc⟩ := ZF.exists_constantFunction zf I (source := w) root.property
  obtain ⟨t₀,tt,tc⟩ := ZF.exists_constantFunction zf I (source := w) hA
  obtain ⟨o,_,ow⟩ := hw.1.1
  have tail : Eventually I w f₀ (d.params 1) := ⟨o,ow,fun i iw _ => (fc i _).mpr ⟨iw,rfl⟩⟩
  have reps : AssignmentReps hN d f₀ t₀ := by
    intro j a C ja jC
    obtain rfl := ((fc j a).mp ja).2
    obtain rfl := ((tc j C).mp jC).2
    exact ⟨name,rep⟩
  have atoms : AtomicEquations hN d B := by
    intro a ha aHS b hb bHS A D ca cb
    have generic := ground_filter_correct hN d inside poset filter
    have eqs := class_atoms hN d inside groundZF core generic.toDirectedConditions ⟨a,ha⟩ ⟨b,hb⟩ A D aHS bHS ca cb
    exact ⟨eqs.1,(edges A D).trans eqs.2⟩
  refine ⟨G,Q,B,c,T,f₀,t₀,through.1,parentFilter,poset,filter,es,ps,model,ts,(es f₀).mpr ff,tail,(ts t₀).mpr tt,reps,
    ⟨carrier,makeClass hN g' η,atoms⟩,?_,?_⟩
  · intro hOrder hChoice φ hφ
    have generic := ground_filter_correct hN d inside poset filter
    have truth := quotient_source_truth hN g' η inside groundZF core generic carrier edges φ Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i)
    refine truth.mpr ⟨root,filter.1,?_⟩
    let v := groundParameters d inside
    have forced := ForcingTargetTheory.forces_target groundZF hOrder hChoice v core (core_top groundZF v core) φ hφ
    simpa only [hsBody,systemOrder,groundParameters,codedGround,v,root,d,g',η,Ground.useFilter,
      Ground.up,GroundData.map,SetTheory.Env.push,Fin.cases_succ] using! forced
  intro a len F r prog
  let sf : Frame (n+5) := {s.up with program := 0}
  obtain ⟨H,history,unique⟩ := history_exists_unique hN (ρ.push F) sf (0 : Fin (n+4)).succ prog.2.1.2.1.1
  have actualHistory : History hN d P R F pairs len H := history
  obtain ⟨U,seval⟩ := SetTheory.Internal.seval_exists_l I zf Q B T F prog.2.1.2.1.1
  let v : Data (V).Domain := ⟨d,w,P,R,E,pairs,Q,B,T,F,len,H,U⟩
  have m : ModelData hN v :=
    ⟨(fun p hp => ((poset.1 p).mp hp).1),down_on_core hN d inside groundZF core poset,atoms,
      order,filter,hw,es,ps,ts,carrier,prog.2.1,actualHistory,seval⟩
  have coveredRows : covered hN v := by
    intro j node f row hf finite
    obtain ⟨b,key⟩ := (I).total F j
    have jn := (prog.2.1.2.1.2.2 j).mpr ⟨node,row⟩
    have legal : SetTheory.Internal.Sformula_d I w b len F j := ⟨key,prog.2.1,jn⟩
    exact dec b len F j H node f legal history row ((es f).mp hf) finite
  have agreement := model_truth hN m coveredRows r prog.2.2
  refine ⟨H,actualHistory,unique,?_⟩
  intro f hf finite t ht pair
  exact (SetTheory.Internal.satisfies_decode_l I zf.1 model prog ts).trans (agreement f hf finite t ht pair)

/-- One quotient satisfies the internal truth lemma and its filter also meets
all dense sets of the given countable parent with the same membership on the ground. -/
theorem one_model_all_codes_over {n} (env : Env V n) (g : Ground n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (groundZF : FirstOrder.Theory.Models (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core groundZF (groundParameters (g.map env.bound) inside))
    {w J X B₀ : (V).Domain} (hw : (V).IsOmega w)
    (index : (V).IsSetInjectionFromTo I J X w) (inc : (V).MemberSubset (env.bound g.carrier) X)
    (edge : ∀ a, (V).mem a (env.bound g.carrier) → ∀ b, (V).mem b (env.bound g.carrier) →
      ((V).PairMember I a b (env.bound g.relation) ↔ (V).PairMember I a b B₀)) :
    ∃ P R G E pairs Q B c T f₀ t₀, let d := (g.up.useFilter 0).map (env.push G).bound
      GenericThrough.GroundFilter I X P R B₀ (d.params 1) G ∧ Poset hN d P R ∧ GenericThrough.GroundFilter I d.carrier P R d.relation (d.params 1) G ∧
      (V).IsFunctionSpace I E w d.carrier ∧ (V).IsCartesianProduct I pairs E P ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T w Q ∧
      (V).mem f₀ E ∧ Eventually I w f₀ (d.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hN d f₀ t₀ ∧
      NamedQuotient hN d Q B ∧
      (Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct
          (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩))) →
        ConstructionDirectedCardinality.Choice (M := codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) →
        ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
          groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      AllCodes hN d w P R E pairs c T := by
  let zf := ModelTransfer.project_models_iff.mp hN
  let ground := g.map env.bound
  obtain ⟨P,R,poset⟩ := makePoset hN env g
  obtain ⟨E,es⟩ := ZF.exists_functionSpace zf I w ground.carrier
  obtain ⟨pairs,ps⟩ := ZF.exists_cartesianProduct zf I E P
  have top := (poset.1 (ground.params 1)).mpr ⟨inside 1,core_top groundZF _ core⟩
  obtain ⟨G,Q,B,c,T,f,t,_,data⟩ := model_through_condition hN env g inside groundZF core hw index
    inc edge poset es ps (ground.params 1) top
  exact ⟨P,R,G,E,pairs,Q,B,c,T,f,t,data⟩

/-- A common quotient and generic for all ambient internal codes. The constant
paired assignments are exhibited, so the conclusion applies to closed sentences. -/
theorem one_model_all_codes {n} (env : Env V n) (g : Ground n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (groundZF : FirstOrder.Theory.Models (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core groundZF (groundParameters (g.map env.bound) inside))
    {w J : (V).Domain} (hw : (V).IsOmega w)
    (index : (V).IsSetInjectionFromTo I J (env.bound g.carrier) w) :
    ∃ P R G E pairs Q B c T f₀ t₀, let d := (g.up.useFilter 0).map (env.push G).bound
      Poset hN d P R ∧ GenericThrough.GroundFilter I d.carrier P R d.relation (d.params 1) G ∧
      (V).IsFunctionSpace I E w d.carrier ∧ (V).IsCartesianProduct I pairs E P ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T w Q ∧
      (V).mem f₀ E ∧ Eventually I w f₀ (d.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hN d f₀ t₀ ∧
      NamedQuotient hN d Q B ∧
      (Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct
          (codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩))) →
        ConstructionDirectedCardinality.Choice (M := codedGround hN (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) →
        ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
          groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      AllCodes hN d w P R E pairs c T := by
  obtain ⟨P,R,G,E,pairs,Q,B,c,T,f,t,_,rest⟩ := one_model_all_codes_over hN env g inside groundZF core hw index
    (fun _ h => h) (fun _ _ _ _ => Iff.rfl)
  exact ⟨P,R,G,E,pairs,Q,B,c,T,f,t,rest⟩


private def rawAtomAt {n} (g : Ground n) (eq : Bool) (a b p : Fin n) : Project.Formula 1 n :=
  readGround g.carrier g.relation (Fin.lastCases p (Fin.lastCases b (Fin.lastCases a g.params))) (atomicBody eq)
derive_free_closed rawAtomAt

private theorem rawAtomAt_sat {n} (env : Env V n) (g : Ground n) (eq : Bool) (a b p : Fin n) :
    Project.Formula.satisfies env (rawAtomAt g eq a b p) ↔ RawAtom hN (g.map env.bound) eq (env.bound a) (env.bound b) (env.bound p) := by
  simp only [rawAtomAt,RawAtom,inGround,readGround_correct hN,mapLast]
  rfl

private def downAt {n} (s : Data (Fin n)) (eq : Bool) : Project.Formula 1 n :=
  let t := s.up.up.up.up
  Project.Formula.forallMem (.bound s.ground.carrier) (Project.Formula.forallMem (.bound s.up.ground.carrier)
    (Project.Formula.forallMem (.bound s.up.up.P) (Project.Formula.forallMem (.bound s.up.up.up.P)
      (.imp (Project.Formula.orderedPairMem conv .newest (.bound 1) (.bound t.R)) (.imp
        (rawAtomAt t.ground eq 3 2 1) (rawAtomAt t.ground eq 3 2 0))))))
derive_free_closed downAt

private theorem downAt_sat {n} (env : Env V n) (s : Data (Fin n)) (eq : Bool) :
    Project.Formula.satisfies env (downAt s eq) ↔ AtomicDown hN (s.ground.map env.bound) (env.bound s.P) (env.bound s.R) eq := by
  simp only [downAt,AtomicDown,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,rawAtomAt_sat hN]
  rfl

private theorem atoms_sat {n} (env : Env V n) (g : Ground n) (B : Fin n) :
    Project.Formula.satisfies env (atomicTruth g B) ↔ AtomicEquations hN (g.map env.bound) (env.bound B) := by
  simp only [atomicTruth,AtomicEquations,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hN),
    Project.Formula.satisfies_orderedPairMem_iff I,atHS hN,atClass hN,atAtom hN]
  rfl

private def coveredAt {n} (s : Data (Fin n)) : Project.Formula 1 n :=
  let t := s.up.up.up
  .forallE (.forallE (.forallE (.imp (Project.Formula.orderedPairMem conv (.bound 2) (.bound 1) (.bound t.program))
    (.imp (.mem .newest (.bound t.assignments)) (.imp (eventualAt t.w 0 (t.ground.params 1))
      (decidesAt t.frame t.ground.filter t.forceHistory 0 1))))))
derive_free_closed coveredAt

private theorem coveredAt_sat {n} (env : Env V n) (s : Data (Fin n)) :
    Project.Formula.satisfies env (coveredAt s) ↔ covered hN (s.map env.bound) := by
  simp only [coveredAt,covered,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,Project.Formula.satisfies_mem_iff,eventualAt_sat hN,decidesAt_sat hN]
  rfl

/-- The original-kernel truth lemma. Its premises describe the actual
atomic forcing laws, quotient, tables and generic filter; no compound
truth equation or induction principle is assumed. -/
def uniformSentence {n} (s : Data (Fin n)) : Project.Sentence where
  formula := Project.Formula.forallClosure n ([
    Project.Formula.subset (.bound s.P) (.bound s.ground.carrier),downAt s false,downAt s true,
    atomicTruth s.ground s.membership,GenericThrough.preorder conv s.P s.R,
    GenericThrough.genericFilter conv s.ground.carrier s.ground.relation s.P s.R (s.ground.params 1) s.ground.filter,
    Project.Formula.isOmega (.bound s.w),
    Project.Formula.isFunctionSpace conv (.bound s.assignments) (.bound s.w) (.bound s.ground.carrier),
    Project.Formula.isCartesianProduct conv (.bound s.pairs) (.bound s.assignments) (.bound s.P),
    Project.Formula.isFunctionSpace conv (.bound s.classAssignments) (.bound s.w) (.bound s.Q),
    .forallE (.iff (.mem .newest (.bound s.Q.succ)) (represented s.up.ground 0)),
    SetTheory.Internal.sfm_m (𝒞 := conv) (.bound s.w) (.bound s.len) (.bound s.program),
    historyAt s.frame s.pairs s.len s.forceHistory,
    SetTheory.Internal.seval_m (𝒞 := conv) (.bound s.Q) (.bound s.membership) (.bound s.classAssignments)
      (.bound s.program) (.bound s.len) (.bound s.truthHistory),coveredAt s].foldr (.imp · ·)
      (Project.Formula.forallMem (.bound s.len) (agreeAt s.up 0)))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Project.Formula.subset,Project.Formula.isOmega,
    Project.Formula.isFunctionSpace,SetTheory.Internal.seval_closed_l]

theorem uniform_truth_kernel {n} (s : Data (Fin n)) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (uniformSentence s)) := by
  apply ModelTransfer.derives
  intro N hN
  let pairI := KuratowskiZF.interpretation hN
  have zf := ModelTransfer.project_models_iff.mp hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) (uniformSentence s)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : Env (Project.FirstOrderSemantics.reduct N) n := ⟨bound,free⟩
  simp only [List.foldr,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_subset_iff,downAt_sat hN,
    atoms_sat hN,GenericThrough.preorder_sat pairI,GenericThrough.genericFilter_sat pairI,Project.Formula.satisfies_isOmega_iff,
    Project.Formula.satisfies_isFunctionSpace_iff pairI zf.1,Project.Formula.satisfies_isCartesianProduct_iff pairI,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,atRep hN,
    SetTheory.Internal.sfm_sat_l pairI zf.1,historyAt_sat hN,SetTheory.Internal.seval_sat_l pairI zf.1,coveredAt_sat hN,
    Project.Formula.satisfies_forallMem_iff,agreeAt_sat hN]
  intro sub memDown eqDown atoms pre filt hw es prod ts carrier program force truth ready
  have allDown : ∀ eq, AtomicDown hN (s.ground.map bound) (bound s.P) (bound s.R) eq := by
    intro eq
    cases eq
    · exact memDown
    · exact eqDown
  have m : ModelData hN (s.map bound) := ⟨sub,allDown,atoms,pre,filt,hw,es,prod,ts,carrier,program,force,truth⟩
  exact uniform_truth hN env s m ready

end PPAC.Migration.InternalQuotientTruth
