import PPAC.Migration.SymmetricQuotient
import PPAC.Companion.YesMetaZFC.SetTheory.Definitional.Project.Predicate

namespace PPAC.Migration.InternalForcingTable
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Project SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
private abbrev conv := PureKuratowskiProject.convention

structure Frame (n : Nat) where
  ground : Ground n
  conditions : Fin n
  order : Fin n
  program : Fin n

def Frame.up {n} (s : Frame n) : Frame (n+1) :=
  ⟨s.ground.up,s.conditions.succ,s.order.succ,s.program.succ⟩

private def edge {n} (a b t : Fin n) : Project.Formula 1 n :=
  Project.Formula.orderedPairMem conv (.bound a) (.bound b) (.bound t)
derive_free_closed edge

/-- Previous forced rows are sets of pairs (name assignment, condition). -/
def previous {n} (H r f p : Fin n) : Project.Formula 1 n :=
  .existsE (.conj (edge r.succ 0 H.succ) (edge f.succ p.succ 0))
derive_free_closed previous

/-- The ground's very same Eq and Mem forcing predicates on the two
names read from the internal assignment. -/
def atom {n} (s : Frame n) (eq : Bool) (f p i j : Fin n) : Project.Formula 1 n :=
  let g := s.up.up.ground
  .existsE (.existsE (.conj (edge i.succ.succ 1 f.succ.succ) (.conj (edge j.succ.succ 0 f.succ.succ)
    (readGround g.carrier g.relation
      (Fin.lastCases p.succ.succ (Fin.lastCases 0 (Fin.lastCases 1 g.params))) (atomicBody eq)))))
derive_free_closed atom

def norRow {n} (s : Frame n) (H f p i j : Fin n) : Project.Formula 1 n :=
  Project.Formula.forallMem (.bound s.conditions) (.imp (edge 0 p.succ s.up.order)
    (.neg (.disj (previous H.succ i.succ f.succ 0) (previous H.succ j.succ f.succ 0))))
derive_free_closed norRow

def exRow {n} (s : Frame n) (H f p i j : Fin n) : Project.Formula 1 n :=
  Project.Formula.forallMem (.bound s.conditions) (.imp (edge 0 p.succ s.up.order)
    (Project.Formula.existsMem (.bound s.up.conditions) (.conj (edge 0 1 s.up.up.order)
      (Project.Formula.existsMem (.bound s.up.up.ground.carrier) (.conj (hs s.up.up.up.ground 0)
        (.existsE (.conj (SetTheory.Internal.senv_update_m (𝒞 := conv)
          (.bound f.succ.succ.succ.succ) (.bound i.succ.succ.succ.succ) (.bound 1) .newest)
          (previous H.succ.succ.succ.succ j.succ.succ.succ.succ 0 2))))))))
derive_free_closed exRow

private def decoded {n} (s : Frame n) (H f p c : Fin n) : Project.Formula 1 n :=
  let tag (k : Nat) := SetTheory.Internal.sop_m (𝒞 := conv) k (.bound c.succ.succ) (.bound 1) (.bound 0)
  let t := s.up.up
  .existsE (.existsE (.disj (.conj (tag 0) (atom t false f.succ.succ p.succ.succ 1 0))
    (.disj (.conj (tag 1) (atom t true f.succ.succ p.succ.succ 1 0))
      (.disj (.conj (tag 2) (norRow t H.succ.succ f.succ.succ p.succ.succ 1 0))
        (.conj (tag 3) (exRow t H.succ.succ f.succ.succ p.succ.succ 1 0))))))
derive_free_closed decoded

/-- The next ordinal is the domain of the already constructed history. -/
def atRow {n} (s : Frame n) (H key : Fin n) : Project.Formula 1 n :=
  let t := s.up.up.up.up
  .existsE (.existsE (.existsE (.existsE (.conj
    (Project.Formula.isDomain conv (.bound 3) (.bound H.succ.succ.succ.succ))
    (.conj (edge 3 2 t.program) (.conj (conv.code (.bound key.succ.succ.succ.succ) (.bound 1) .newest)
      (decoded t H.succ.succ.succ.succ 1 0 2)))))))
derive_free_closed atRow

/-- The row is obtained by Separation in the single ambient set of
assignment-condition pairs. This operator is independent of the generic. -/
def query {n} (s : Frame n) : BinarySchema n := ⟨atRow s.up.up 1 0,atRow_freeClosed ..⟩

def step {n} (s : Frame n) (pairs : Fin n) : BinarySchema n where
  body := .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound pairs.succ.succ.succ))
      (Project.binary_pred_m (query s) (fun i => .bound i.succ.succ.succ) (.bound 2) .newest)))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]

private theorem step_total {N : SetTheory.Structure} (zf : N.Models ZF) {n} (env : Env N n)
    (s : Frame n) (pairs : Fin n) (H : N.Domain) :
    ∃ Y, (step s pairs).denote env H Y ∧ ∀ Z, (step s pairs).denote env H Z → Z = Y := by
  let test : UnarySchema (n+1) := ⟨(query s).body,(query s).freeClosed⟩
  obtain ⟨Y,read⟩ := ZF.separation_exists_d zf test (env.push H) (env.bound pairs)
  have spec (Z : N.Domain) : (step s pairs).denote env H Z ↔
      ∀ x, N.mem x Z ↔ N.mem x (env.bound pairs) ∧ test.denote (env.push H) x := by
    simp only [step,BinarySchema.denote,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
      Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_conj_iff,Project.binary_pred_sat_l]
    rfl
  exact ⟨Y,(spec Y).mpr read,fun Z hZ => zf.1.eq_of_same_members Z Y (fun x => ((spec Z).mp hZ x).trans (read x).symm)⟩

def tableExists {n} (s : Frame n) (pairs len : Fin n) : Project.Formula 1 n :=
  .existsE (Project.Formula.isRecursiveSequence conv (step s pairs)
    (Definitional.TermVector.ofFn (fun i => .bound i.succ)) .newest (.bound len.succ))

@[simp] theorem tableExists_closed {n} (s : Frame n) (pairs len : Fin n) : (tableExists s pairs len).FreeClosed := by
  simp only [tableExists,Definitional.Formula.FreeClosed]
  apply Project.Formula.isRecursiveSequence_freeClosed
  · intro i
    simp only [Definitional.TermVector.get_ofFn]
    rfl
  · rfl
  · rfl

/-- Statement for arbitrary internal program length. Bind the table after
fixing every forcing parameter and the bounding set of pairs. -/
def tableSentence {n} (s : Frame n) (pairs len : Fin n) : Project.Sentence where
  formula := Project.Formula.forallClosure n (.imp (Project.Formula.isOrdinal (.bound len))
    (tableExists s pairs len))
  freeClosed := by
    apply (Definitional.Formula.freeClosed_forallClosure _).mpr
    simp only [Definitional.Formula.FreeClosed]
    constructor
    · simp -implicitDefEqProofs [Project.Formula.isOrdinal,Definitional.Formula.FreeClosed]
    · exact tableExists_closed ..

theorem table_kernel_certificate {n} (s : Frame n) (pairs len : Fin n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (tableSentence s pairs len)) := by
  apply ModelTransfer.derives
  intro N hN
  let I := KuratowskiZF.interpretation hN
  have zf := ModelTransfer.project_models_iff.mp hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) (tableSentence s pairs len)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct N) n := ⟨bound,free⟩
  simp only [tableExists,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOrdinal_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_isRecursiveSequence_iff I zf.1]
  intro ord
  have total : (Project.FirstOrderSemantics.reduct N).IsClassFunctionOnTransfiniteSequences I
      ((step s pairs).denote env) := fun H _ => step_total zf env s pairs H
  obtain ⟨H,ok⟩ := ZF.recursiveSequence_exists zf I env (step s pairs) total ord
  have args : (Definitional.TermVector.ofFn (fun i : Fin n => (.bound i.succ : Project.Term (n+1)))).evalEnv (env.push H) = env := by
    rw [SetTheory.Env.mk.injEq]
    constructor
    · funext i
      simp only [Definitional.TermVector.evalEnv,Definitional.TermVector.eval,Definitional.TermVector.get_ofFn]
      rfl
    · rfl
  refine ⟨H,?_⟩
  change (Project.FirstOrderSemantics.reduct N).IsRecursiveSequence I
    ((step s pairs).denote ((Definitional.TermVector.ofFn (fun i : Fin n => (.bound i.succ : Project.Term (n+1)))).evalEnv (env.push H))) H (bound len)
  rw [args]
  exact ok


/-- The pair bound is produced in ambient ZF from all assignments of the
ambient omega into the coded ground and all actual conditions. -/
def programSentence {n} (s : Frame n) (w code len root : Fin n) : Project.Sentence where
  formula := Project.Formula.forallClosure n (.imp
    (SetTheory.Internal.sformula_m (𝒞 := conv) (.bound w) (.bound code) (.bound len) (.bound s.program) (.bound root))
    (.existsE (.existsE (.conj (Project.Formula.isFunctionSpace conv (.bound 1) (.bound w.succ.succ)
      (.bound s.up.up.ground.carrier)) (.conj (Project.Formula.isCartesianProduct conv .newest (.bound 1)
      (.bound s.up.up.conditions)) (tableExists s.up.up 0 len.succ.succ))))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Project.Formula.isFunctionSpace]

theorem internal_program_kernel {n} (s : Frame n) (w code len root : Fin n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (programSentence s w code len root)) := by
  apply ModelTransfer.derives
  intro N hN
  let I := KuratowskiZF.interpretation hN
  have zf := ModelTransfer.project_models_iff.mp hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) (programSentence s w code len root)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct N) n := ⟨bound,free⟩
  simp only [Project.Formula.satisfies_imp_iff,SetTheory.Internal.sformula_sat_l I zf.1,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_isFunctionSpace_iff I zf.1,Project.Formula.satisfies_isCartesianProduct_iff I]
  intro program
  obtain ⟨assignments,ha⟩ := ZF.exists_functionSpace zf I (bound w) (bound s.ground.carrier)
  obtain ⟨pairs,hp⟩ := ZF.exists_cartesianProduct zf I assignments (bound s.conditions)
  refine ⟨assignments,pairs,ha,hp,?_⟩
  let frame := s.up.up
  let ρ := (env.push assignments).push pairs
  let S := tableSentence frame 0 len.succ.succ
  have certified := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) S).mp
    ((table_kernel_certificate frame 0 len.succ.succ).semantically_entails N hN)
  have atBound := (Project.Formula.satisfies_forallClosure_iff free _).mp (certified free) ρ.bound
  exact (Project.Formula.satisfies_imp_iff ..).mp atBound ((Project.Formula.satisfies_isOrdinal_iff ..).mpr program.2.1.2.1.1)


section RowEquations
universe u
variable {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct N
local notation "I" => KuratowskiZF.interpretation hN

def ForcesRow (H r f p : (V).Domain) := ∃ Y, (V).PairMember I r Y H ∧ (V).PairMember I f p Y

theorem previous_sat {n} (env : Env V n) (H r f p : Fin n) :
    Project.Formula.satisfies env (previous H r f p) ↔
      ForcesRow hN (env.bound H) (env.bound r) (env.bound f) (env.bound p) := by
  simp only [previous,edge,ForcesRow,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I]
  rfl

def AtomValue (g : GroundData (V).Domain) (eq : Bool) (f p i j : (V).Domain) :=
  ∃ a b, (V).PairMember I i a f ∧ (V).PairMember I j b f ∧
    inGround hN g (appendValue p (appendValue b (appendValue a g.params))) (atomicBody eq)

private theorem atom_sat {n} (env : Env V n) (s : Frame n) (eq : Bool) (f p i j : Fin n) :
    Project.Formula.satisfies env (atom s eq f p i j) ↔
      AtomValue hN (s.ground.map env.bound) eq (env.bound f) (env.bound p) (env.bound i) (env.bound j) := by
  simp only [atom,edge,AtomValue,inGround,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,readGround_correct hN,mapLast]
  rfl

def Witness (g : GroundData (V).Domain) (H f p i j : (V).Domain) :=
  ∃ a, (V).mem a g.carrier ∧ isHS hN g a ∧ ∃ b,
    SetTheory.Internal.Senv_update_d I f i a b ∧ ForcesRow hN H j b p

def RowClause (g : GroundData (V).Domain) (P R H f p i j : (V).Domain) : Nat → Prop
  | 0 => AtomValue hN g false f p i j
  | 1 => AtomValue hN g true f p i j
  | 2 => ∀ q, (V).mem q P → (V).PairMember I q p R → ¬ (ForcesRow hN H i f q ∨ ForcesRow hN H j f q)
  | _ => ∀ q, (V).mem q P → (V).PairMember I q p R → ∃ r,
      (V).mem r P ∧ (V).PairMember I r q R ∧ Witness hN g H f r i j

private theorem nor_sat {n} (env : Env V n) (s : Frame n) (H f p i j : Fin n) :
    Project.Formula.satisfies env (norRow s H f p i j) ↔ RowClause hN (s.ground.map env.bound)
      (env.bound s.conditions) (env.bound s.order) (env.bound H) (env.bound f) (env.bound p) (env.bound i) (env.bound j) 2 := by
  simp only [norRow,edge,RowClause,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_orderedPairMem_iff I,previous_sat hN]
  rfl

private theorem ex_sat {n} (env : Env V n) (s : Frame n) (H f p i j : Fin n) :
    Project.Formula.satisfies env (exRow s H f p i j) ↔ RowClause hN (s.ground.map env.bound)
      (env.bound s.conditions) (env.bound s.order) (env.bound H) (env.bound f) (env.bound p) (env.bound i) (env.bound j) 3 := by
  simp only [exRow,edge,RowClause,Witness,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,SetTheory.Internal.senv_update_sat_l I (ModelTransfer.extensionality hN),
    atHS hN,previous_sat hN]
  rfl

private def Node (g : GroundData (V).Domain) (P R H f p c : (V).Domain) :=
  ∃ i j, (SetTheory.Internal.Sop_d I 0 c i j ∧ AtomValue hN g false f p i j) ∨
    (SetTheory.Internal.Sop_d I 1 c i j ∧ AtomValue hN g true f p i j) ∨
    (SetTheory.Internal.Sop_d I 2 c i j ∧ RowClause hN g P R H f p i j 2) ∨
    (SetTheory.Internal.Sop_d I 3 c i j ∧ RowClause hN g P R H f p i j 3)

private theorem decoded_sat {n} (env : Env V n) (s : Frame n) (H f p c : Fin n) :
    Project.Formula.satisfies env (decoded s H f p c) ↔ Node hN (s.ground.map env.bound)
      (env.bound s.conditions) (env.bound s.order) (env.bound H) (env.bound f) (env.bound p) (env.bound c) := by
  simp only [decoded,Node,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_disj_iff,
    Project.Formula.satisfies_conj_iff,SetTheory.Internal.sop_sat_l I,atom_sat hN,nor_sat hN,ex_sat hN]
  rfl

private theorem step_read {n} (env : Env V n) (s : Frame n) (pairs : Fin n) (H Y : (V).Domain) :
    (step s pairs).denote env H Y ↔ ∀ z, (V).mem z Y ↔ (V).mem z (env.bound pairs) ∧
      ∃ r c f p, (V).IsDomainOf I r H ∧ (V).PairMember I r c (env.bound s.program) ∧ (I).Codes z f p ∧
        Node hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) H f p c := by
  simp only [step,BinarySchema.denote,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_conj_iff,Project.binary_pred_sat_l]
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr Iff.rfl
  simp only [query,atRow,edge,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_isDomain_iff I,Project.Formula.satisfies_orderedPairMem_iff I,
    (I).satisfies_code_iff,decoded_sat hN]
  rfl

private theorem decode_op {g : GroundData (V).Domain} {P R H f p c i j}
    (k : Fin 4) (op : SetTheory.Internal.Sop_d I k.val c i j) :
    Node hN g P R H f p c ↔ RowClause hN g P R H f p i j k.val := by
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)
  constructor
  · rintro ⟨a,b,(⟨tag,h⟩ | ⟨tag,h⟩ | ⟨tag,h⟩ | ⟨tag,h⟩)⟩ <;>
      obtain ⟨he,rfl,rfl⟩ := SetTheory.Internal.sop_injective_l I kp op tag <;> rw [he] <;> exact h
  · intro h
    refine ⟨i,j,?_⟩
    rcases k with ⟨k,hk⟩
    match k with
    | 0 => exact Or.inl ⟨op,h⟩
    | 1 => exact Or.inr (Or.inl ⟨op,h⟩)
    | 2 => exact Or.inr (Or.inr (Or.inl ⟨op,h⟩))
    | 3 => exact Or.inr (Or.inr (Or.inr ⟨op,h⟩))
    | k+4 => omega

private theorem restricted_read {cut H r child} (res : (V).IsRestrictionOf I cut H r)
    (before : (V).mem child r) (f p) : ForcesRow hN cut child f p ↔ ForcesRow hN H child f p := by
  apply exists_congr
  intro Y
  exact and_congr ((res.2 child Y).trans ⟨And.right,fun h => ⟨before,h⟩⟩) Iff.rfl

private theorem full_history {g : GroundData (V).Domain} {P R cut H r f p i j}
    (res : (V).IsRestrictionOf I cut H r) (k : Fin 4)
    (refs : match k.val with | 0 | 1 => True | 2 => (V).mem i r ∧ (V).mem j r | _ => (V).mem j r) :
    RowClause hN g P R cut f p i j k.val ↔ RowClause hN g P R H f p i j k.val := by
  rcases k with ⟨k,hk⟩
  match k with
  | 0 => exact Iff.rfl
  | 1 => exact Iff.rfl
  | 2 => simp only [RowClause,restricted_read hN res refs.1,restricted_read hN res refs.2]
  | k+3 => simp only [RowClause,Witness,restricted_read hN res refs]

/-- History of one program with a specific carrier, order and product bound;
the semantic relation does not mention any placement of the parameters. -/
def History (g : GroundData (V).Domain) (P R F pairs len H : (V).Domain) :=
  (V).IsRecursiveSequence I (fun cut Y => ∀ z, (V).mem z Y ↔ (V).mem z pairs ∧
    ∃ r c f p, (V).IsDomainOf I r cut ∧ (V).PairMember I r c F ∧ (I).Codes z f p ∧
      Node hN g P R cut f p c) H len

theorem history_eq {n} (env : Env V n) (s : Frame n) (pairs : Fin n) (len H : (V).Domain) :
    (V).IsRecursiveSequence I ((step s pairs).denote env) H len ↔
      History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order)
        (env.bound s.program) (env.bound pairs) len H := by
  unfold History
  have eqn := funext (fun cut => funext (fun Y => propext (step_read hN env s pairs cut Y)))
  rw [eqn]

/-- Evaluate an instruction of the decoded history at a specified condition. -/
theorem history_row_equation {g : GroundData (V).Domain} {P R F pairs w len H row c i j f p E}
    (program : SetTheory.Internal.Sfm_d I w len F) (table : History hN g P R F pairs len H)
    (domain : (V).IsCartesianProduct I pairs E P) (valid : (V).mem f E) (condition : (V).mem p P)
    (inst : (V).PairMember I row c F) (k : Fin 4) (op : SetTheory.Internal.Sop_d I k.val c i j) :
    ForcesRow hN H row f p ↔ RowClause hN g P R H f p i j k.val := by
  have hr := (program.2.1.2.2 row).mpr ⟨c,inst⟩
  obtain ⟨Y,hY⟩ := (table.1.2.2 row).mp hr
  obtain ⟨cut,res,read⟩ := table.2 row hr Y hY
  have hd := (table.restriction hr res).1.2.2
  have eqn : ForcesRow hN H row f p ↔ Node hN g P R cut f p c := by
    constructor
    · rintro ⟨B,hB,z,key,entry⟩
      have same := table.1.2.1.2 row B Y hB hY
      obtain ⟨_,r,d,x,q,dom,ins,key',rule⟩ := (read z).mp (same ▸ entry)
      obtain rfl := dom.eq (ModelTransfer.extensionality hN) hd
      obtain rfl := program.2.1.2.1.2 _ _ _ ins inst
      obtain ⟨rfl,rfl⟩ := (I).injective key' key
      exact rule
    · intro rule
      obtain ⟨z,key⟩ := (I).total f p
      exact ⟨Y,hY,z,key,(read z).mpr ⟨(domain z).mpr ⟨f,valid,p,condition,key⟩,row,c,f,p,hd,inst,key,rule⟩⟩
  apply eqn.trans ((decode_op hN k op).trans ?_)
  apply full_history hN res k
  rcases program.2.2 row c inst with ⟨a,b,t,hi,hj⟩ | ⟨a,b,t,hi,hj⟩ | ⟨a,b,t,hi,hj⟩ | ⟨a,b,t,hi,hj⟩ <;>
    obtain ⟨eq,rfl,rfl⟩ := SetTheory.Internal.sop_injective_l I (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)) op t <;>
    rw [eq]
  · trivial
  · trivial
  · exact ⟨hi,hj⟩
  · exact hj

/-- Read any legal internal instruction from the actual recursively constructed
table; operands refer to the complete table at earlier rows. -/
theorem row_equation {n} (env : Env V n) (s : Frame n) (pairs : Fin n) {w len H row c i j f p E}
    (program : SetTheory.Internal.Sfm_d I w len (env.bound s.program))
    (table : (V).IsRecursiveSequence I ((step s pairs).denote env) H len)
    (domain : (V).IsCartesianProduct I (env.bound pairs) E (env.bound s.conditions))
    (valid : (V).mem f E) (condition : (V).mem p (env.bound s.conditions))
    (inst : (V).PairMember I row c (env.bound s.program)) (k : Fin 4)
    (op : SetTheory.Internal.Sop_d I k.val c i j) :
    ForcesRow hN H row f p ↔ RowClause hN (s.ground.map env.bound) (env.bound s.conditions)
      (env.bound s.order) H f p i j k.val := by
  exact history_row_equation hN program ((history_eq hN env s pairs len H).mp table) domain valid condition inst k op

def historyAt {n} (s : Frame n) (pairs len H : Fin n) : Project.Formula 1 n :=
  Project.Formula.isRecursiveSequence conv (step s pairs)
    (Definitional.TermVector.ofFn (fun i => .bound i)) (.bound H) (.bound len)

@[simp] theorem historyAt_closed {n} (s : Frame n) (pairs len H : Fin n) : (historyAt s pairs len H).FreeClosed := by
  apply Project.Formula.isRecursiveSequence_freeClosed
  · intro i
    simp only [Definitional.TermVector.get_ofFn]
    rfl
  · rfl
  · rfl

theorem historyAt_sat {n} (env : Env V n) (s : Frame n) (pairs len H : Fin n) :
    Project.Formula.satisfies env (historyAt s pairs len H) ↔
      History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order)
        (env.bound s.program) (env.bound pairs) (env.bound len) (env.bound H) := by
  rw [historyAt,Project.Formula.satisfies_isRecursiveSequence_iff I (ModelTransfer.extensionality hN)]
  have args : (Definitional.TermVector.ofFn (fun i : Fin n => (.bound i : Project.Term n))).evalEnv env = env := by
    rw [SetTheory.Env.mk.injEq]
    constructor
    · funext i
      simp only [Definitional.TermVector.evalEnv,Definitional.TermVector.eval,Definitional.TermVector.get_ofFn]
      rfl
    · rfl
  rw [args]
  exact history_eq hN env s pairs _ _

theorem history_exists_unique {n} (env : Env V n) (s : Frame n) (pairs : Fin n)
    {len : (V).Domain} (hn : (V).IsOrdinal len) : ∃ H,
    History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) (env.bound s.program) (env.bound pairs) len H ∧
    ∀ B, History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) (env.bound s.program) (env.bound pairs) len B → B = H := by
  have zf := ModelTransfer.project_models_iff.mp hN
  have total : (V).IsClassFunctionOnTransfiniteSequences I ((step s pairs).denote env) := fun H _ => step_total zf env s pairs H
  obtain ⟨H,h⟩ := ZF.recursiveSequence_exists zf I env (step s pairs) total hn
  exact ⟨H,(history_eq hN env s pairs len H).mp h,fun B hb => ZF.recursiveSequence_unique zf I env (step s pairs)
    total ((history_eq hN env s pairs len B).mpr hb) h⟩

end RowEquations

end PPAC.Migration.InternalForcingTable
