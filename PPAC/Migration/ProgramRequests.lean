import PPAC.Migration.InternalForcingTable
import PPAC.Companion.YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

namespace PPAC.Migration.ProgramRequests
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Project
universe u
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem product_countable (zf : M.Models ZF) {w A B C} (hw : M.IsOmega w)
    (ha : M.CardinalLessOrEqual I A w) (hb : M.CardinalLessOrEqual I B w)
    (prod : M.IsCartesianProduct I C A B) : M.CardinalLessOrEqual I C w := by
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection zf I w
  exact ZF.infinite_product_l I zf hw ⟨ZF.omega_cardinal_l I zf hw,id,hid.1⟩ ha hb prod

/-- Each program is an internally finite sequence in the countable alphabet
of instruction triples. Thus all program/root codes form a countable set. -/
theorem codes_countable (zf : M.Models ZF) {w C} (hw : M.IsOmega w)
    (codes : SetTheory.Internal.Scode_d I w C) : M.CardinalLessOrEqual I C w := by
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection zf I w
  have cw : M.CardinalLessOrEqual I w w := ⟨id,hid.1⟩
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct zf I w w
  obtain ⟨Q,hQ⟩ := ZF.exists_cartesianProduct zf I w P
  have cQ := product_countable I zf hw cw (product_countable I zf hw cw cw hP) hQ
  obtain ⟨S,seqs,cS⟩ := ZF.fseq_countable_space_l I zf hw cQ
  obtain ⟨B,blocks⟩ := ZF.exists_cartesianProduct zf I S w
  obtain ⟨J,bound⟩ := product_countable I zf hw cS cw blocks
  have includeCode : M.MemberSubset C B := by
    intro a ha
    obtain ⟨n,F,k,pair,program,root⟩ := (codes a).mp ha
    have inside r (hr : M.mem r n) := hw.transitive zf n program.1 r hr
    have seq : M.IsSetFunctionFromTo I F n Q := by
      refine ⟨program.2.1.2.1,program.2.1.2.2,?_⟩
      intro r hr
      obtain ⟨c,atRow⟩ := (program.2.1.2.2 r).mp hr
      exact ⟨c,SetTheory.Internal.sfm_node_mem_l I zf hw hP hQ (inside r hr) (program.2.2 r c atRow),atRow⟩
    exact (blocks a).mpr ⟨F,(seqs F).mpr ⟨n,program.1,seq⟩,k,inside k root,pair⟩
  obtain ⟨K,res⟩ := ZF.exists_restriction zf I J C
  exact ⟨K,res.isSetFunctionFromTo bound.1 includeCode,fun x y i xi yi =>
    bound.2 x y i (((res.2 x i).mp xi).2) (((res.2 y i).mp yi).2)⟩

/-- Program/root pairs and arbitrary internally finite tuples of ground names
are numbered together in the ambient omega. -/
theorem request_space (zf : M.Models ZF) {w X} (hw : M.IsOmega w) (cx : M.CardinalLessOrEqual I X w) :
    ∃ C S K J, SetTheory.Internal.Scode_d I w C ∧ Fseq_space_d I w X S ∧
      M.IsCartesianProduct I K C S ∧ M.IsSetInjectionFromTo I J K w := by
  obtain ⟨C,hC⟩ := SetTheory.Internal.scode_exists_l I zf hw
  obtain ⟨S,hS,cs⟩ := ZF.fseq_countable_space_l I zf hw cx
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct zf I C S
  obtain ⟨J,hJ⟩ := product_countable I zf hw (codes_countable I zf hw hC) cs hK
  exact ⟨C,S,K,J,hC,hS,hK,hJ⟩


/-- Generic decisions for an ambient relation indexed by an internally
countable set. Inactive omega indices impose no condition. -/
def Decides (P R G : M.Domain) (T : M.Domain → Prop) :=
  ∃ p, M.mem p G ∧ (T p ∨ ∀ q, M.mem q P → M.PairMember I q p R → ¬T q)

private def decisionRow {n} (𝒞 : OrderedPairConvention) (P R T a p : Fin n) : Project.Formula 1 n :=
  .disj (Project.Formula.orderedPairMem 𝒞 (.bound a) (.bound p) (.bound T))
    (Project.Formula.forallMem (.bound P) (.imp (Project.Formula.orderedPairMem 𝒞 .newest (.bound p.succ) (.bound R.succ))
      (.neg (Project.Formula.orderedPairMem 𝒞 (.bound a.succ) .newest (.bound T.succ)))))
derive_free_closed decisionRow

theorem indexed_decisions (zf : M.Models ZF) {w X E P R J K L T base} (hw : M.IsOmega w)
    (ground : M.IsSetInjectionFromTo I J X w) (index : M.IsSetInjectionFromTo I L K w)
    (sub : M.MemberSubset P X) (pre : GenericThrough.IsPre I P R) (start : M.mem base P) :
    ∃ G, GenericThrough.GroundFilter I X P R E base G ∧
      ∀ a, M.mem a K → Decides I P R G (fun q => M.PairMember I a q T) := by
  let ρ : Env M 5 := ((((⟨fun _ => P,fun _ => P⟩ : Env M 1).push R).push T).push L).push K
  let row : BinarySchema 5 := {body := (Project.Formula.forallMem (.bound 2)
    (.imp (Project.Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 4)) (decisionRow 𝒞 7 6 5 0 1)))}
  have meaning i p : row.denote ρ i p ↔ ∀ a, M.mem a K → M.PairMember I a i L →
      (M.PairMember I a p T ∨ ∀ q, M.mem q P → M.PairMember I q p R → ¬M.PairMember I a q T) := by
    simp only [row,BinarySchema.denote,decisionRow,Project.Formula.satisfies_forallMem_iff,
      Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_neg_iff,
      Project.Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨U,hu⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) w P
  obtain ⟨D,_,rows⟩ := ZF.exists_setRelationOn_of_denote zf I row ρ U
  have read {i q} (hi : M.mem i w) (hq : M.mem q P) : M.PairMember I i q D ↔ row.denote ρ i q :=
    ⟨fun e => ((rows i q).mp e).2.2,fun h => (rows i q).mpr ⟨(hu i).mpr (.inl hi),(hu q).mpr (.inr hq),h⟩⟩
  obtain ⟨G,hG,meet⟩ := GenericThrough.for_coded_ground_with_requests I zf hw ground sub pre start (E := E) (D := D) (by
    intro i hi p hp
    by_cases indexed : ∃ a, M.mem a K ∧ M.PairMember I a i L
    · obtain ⟨a,_,ai⟩ := indexed
      by_cases pos : ∃ q, M.mem q P ∧ M.PairMember I q p R ∧ M.PairMember I a q T
      · obtain ⟨q,hq,qp,yes⟩ := pos
        refine ⟨q,hq,qp,(read hi hq).mpr ((meaning i q).mpr ?_)⟩
        intro b _ bi
        exact Or.inl (index.2 a b i ai bi ▸ yes)
      · refine ⟨p,hp,pre.1 p hp,(read hi hp).mpr ((meaning i p).mpr ?_)⟩
        intro b _ bi
        obtain rfl := index.2 a b i ai bi
        exact Or.inr (fun q hq qp yes => pos ⟨q,hq,qp,yes⟩)
    · exact ⟨p,hp,pre.1 p hp,(read hi hp).mpr ((meaning i p).mpr (fun a ha ai => False.elim (indexed ⟨a,ha,ai⟩)))⟩)
  refine ⟨G,hG,?_⟩
  intro a ha
  obtain ⟨i,hi,ai⟩ := index.1.2.2 a ha
  obtain ⟨p,hp,ip⟩ := meet.2.2.2.2 i hi
  exact ⟨p,hp,(meaning i p).mp ((read hi (hG.2.1 p hp)).mp ip) a ha ai⟩

/-- The relation may be any ground-parameterized ambient formula on the
program/root and tuple index. Separation gives all its condition fibers at once. -/
theorem generic_for_programs (zf : M.Models ZF) {w X E P R J base} (hw : M.IsOmega w)
    (ground : M.IsSetInjectionFromTo I J X w) (sub : M.MemberSubset P X)
    (pre : GenericThrough.IsPre I P R) (start : M.mem base P) {n} (query : BinarySchema n) (env : Env M n) :
    ∃ C S K G, SetTheory.Internal.Scode_d I w C ∧ Fseq_space_d I w X S ∧ M.IsCartesianProduct I K C S ∧
      GenericThrough.GroundFilter I X P R E base G ∧
      ∀ a, M.mem a K → Decides I P R G (fun q => query.denote env a q) := by
  obtain ⟨C,S,K,L,codes,tuples,prod,index⟩ := request_space I zf hw ⟨J,ground⟩
  obtain ⟨U,hu⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) K P
  obtain ⟨T,_,read⟩ := ZF.exists_setRelationOn_of_denote zf I query env U
  obtain ⟨G,hG,dec⟩ := indexed_decisions I zf hw ground index sub pre start (T := T) (E := E)
  refine ⟨C,S,K,G,codes,tuples,prod,hG,?_⟩
  intro a ha
  have atP {q} (hq : M.mem q P) : M.PairMember I a q T ↔ query.denote env a q :=
    ⟨fun h => ((read a q).mp h).2.2,fun h => (read a q).mpr ⟨(hu a).mpr (.inl ha),(hu q).mpr (.inr hq),h⟩⟩
  obtain ⟨p,hp,yes|no⟩ := dec a ha
  · exact ⟨p,hp,Or.inl ((atP (hG.2.1 p hp)).mp yes)⟩
  · exact ⟨p,hp,Or.inr (fun q hq qp yes => no q hq qp ((atP hq).mpr yes))⟩


def Tail (w f d n : M.Domain) := ∀ i, M.mem i w → ¬ M.mem i n → M.PairMember I i d f

def Eventually (w f d : M.Domain) := ∃ n, M.mem n w ∧ Tail I w f d n

def Padded (w X d u f : M.Domain) := M.IsSetFunctionFromTo I f w X ∧
  ∃ n, M.mem n w ∧ M.IsDomainOf I n u ∧ M.IsRestrictionOf I u f n ∧ Tail I w f d n

private def padded {n} (𝒞 : OrderedPairConvention) (w X d u f : Fin n) : Project.Formula 1 n :=
  .conj (Project.Formula.isFunctionFromTo 𝒞 (.bound f) (.bound w) (.bound X))
    (Project.Formula.existsMem (.bound w) (.conj (Project.Formula.isDomain 𝒞 .newest (.bound u.succ))
      (.conj (Project.Formula.isRestriction 𝒞 (.bound u.succ) (.bound f.succ) .newest)
        (Project.Formula.forallMem (.bound w.succ) (.imp (.neg (.mem .newest (.bound 1)))
          (Project.Formula.orderedPairMem 𝒞 .newest (.bound d.succ.succ) (.bound f.succ.succ)))))))
derive_free_closed padded

private theorem padded_sat (zf : M.Models ZF) {n} (env : Env M n) (w X d u f : Fin n) :
    Project.Formula.satisfies env (padded 𝒞 w X d u f) ↔
      Padded I (env.bound w) (env.bound X) (env.bound d) (env.bound u) (env.bound f) := by
  simp only [padded,Padded,Tail,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_existsMem_iff,
    Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_isFunctionFromTo_iff I zf.1,
    Project.Formula.satisfies_isDomain_iff I,Project.Formula.satisfies_isRestriction_iff I,
    Project.Formula.satisfies_orderedPairMem_iff I]
  rfl

theorem padded_unique (zf : M.Models ZF) {w X d u f g} (hf : Padded I w X d u f) (hg : Padded I w X d u g) : f = g := by
  obtain ⟨ff,n,_,dn,rf,tf⟩ := hf
  obtain ⟨gg,m,_,dm,rg,tg⟩ := hg
  obtain rfl := dn.eq zf.1 dm
  apply ff.1.1.eq_of_pairMember_iff zf.1 gg.1.1
  intro i x
  by_cases hi : M.mem i n
  · exact ⟨fun h => ((rg.2 i x).mp ((rf.2 i x).mpr ⟨hi,h⟩)).2,
      fun h => ((rf.2 i x).mp ((rg.2 i x).mpr ⟨hi,h⟩)).2⟩
  · constructor
    · intro h
      have iw := ff.input_mem_of_pairMember h
      exact ff.1.2 i x d h (tf i iw hi) ▸ (tg i iw hi)
    · intro h
      have iw := gg.input_mem_of_pairMember h
      exact gg.1.2 i x d h (tg i iw hi) ▸ (tf i iw hi)

theorem prefix_for_assignment (zf : M.Models ZF) {w X d S f} (hw : M.IsOmega w) (seqs : Fseq_space_d I w X S)
    (hf : M.IsSetFunctionFromTo I f w X) (eventual : Eventually I w f d) :
    ∃ u, M.mem u S ∧ Padded I w X d u f := by
  obtain ⟨n,hn,tail⟩ := eventual
  obtain ⟨u,res⟩ := ZF.exists_restriction zf I f n
  have limited := res.isSetFunctionFromTo hf (hw.transitive zf n hn)
  exact ⟨u,(seqs u).mpr ⟨n,hn,limited⟩,hf,n,hn,limited.2.1,res,tail⟩

/-- Every internal single-variable substitution preserves finite support,
even at a nonstandard index. -/
theorem eventually_update (zf : M.Models ZF) {w d f i a g} (hw : M.IsOmega w) (hi : M.mem i w)
    (old : Eventually I w f d) (upd : SetTheory.Internal.Senv_update_d I f i a g) : Eventually I w g d := by
  obtain ⟨n,hn,tail⟩ := old
  have common : ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ M.mem i m := by
    rcases (hw.isOrdinal zf).wellOrder.linear.compare i hi n hn with eq | lt | gt
    · obtain rfl := zf.1.eq_of_same_members i n eq
      obtain ⟨m,s,hm⟩ := hw.1.2 i hi
      exact ⟨m,hm,(fun j hj => (s j).mpr (.inl hj)),s.predecessor_mem⟩
    · exact ⟨n,hn,(fun _ h => h),lt⟩
    · obtain ⟨m,s,hm⟩ := hw.1.2 i hi
      have oi := (hw.isOrdinal zf).mem hi
      exact ⟨m,hm,(fun j hj => (s j).mpr (.inl (oi.transitive n gt j hj))),s.predecessor_mem⟩
  obtain ⟨m,hm,sub,im⟩ := common
  refine ⟨m,hm,?_⟩
  intro j jw jm
  exact (upd.2 j d).mpr (.inr ⟨(fun e => jm (e ▸ im)),tail j jw (fun jn => jm (sub j jn))⟩)


section ActualRequests
open InternalForcingTable SymmetricQuotient
variable {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
local notation "V" => Project.FirstOrderSemantics.reduct N
local notation "I₀" => KuratowskiZF.interpretation hN
private abbrev conv := PureKuratowskiProject.convention

private def witnessAt {n} (s : Frame n) (H f p i j : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound s.ground.carrier) (.conj (hs s.up.ground 0) (.existsE (.conj
    (SetTheory.Internal.senv_update_m (𝒞 := conv) (.bound f.succ.succ) (.bound i.succ.succ) (.bound 1) .newest)
    (previous H.succ.succ j.succ.succ 0 p.succ.succ))))
derive_free_closed witnessAt

private def localQuery {n} (s : Frame n) (H f p c : Fin n) : Project.Formula 1 n :=
  let tag (k : Nat) := SetTheory.Internal.sop_m (𝒞 := conv) k (.bound c.succ.succ) (.bound 1) .newest
  .existsE (.existsE (.disj (.conj (tag 2) (.disj (previous H.succ.succ 1 f.succ.succ p.succ.succ)
    (previous H.succ.succ 0 f.succ.succ p.succ.succ))) (.conj (tag 3)
    (witnessAt s.up.up H.succ.succ f.succ.succ p.succ.succ 1 0))))
derive_free_closed localQuery

def LocalQuery (g : GroundData (V).Domain) (H f p c : (V).Domain) := ∃ i j,
  (SetTheory.Internal.Sop_d I₀ 2 c i j ∧ (ForcesRow hN H i f p ∨ ForcesRow hN H j f p)) ∨
  (SetTheory.Internal.Sop_d I₀ 3 c i j ∧ Witness hN g H f p i j)

private theorem witnessAt_sat {n} (env : Env V n) (s : Frame n) (H f p i j : Fin n) :
    Project.Formula.satisfies env (witnessAt s H f p i j) ↔ Witness hN (s.ground.map env.bound) (env.bound H)
      (env.bound f) (env.bound p) (env.bound i) (env.bound j) := by
  simp only [witnessAt,Witness,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_conj_iff,
    atHS hN,Project.Formula.satisfies_exists_iff,SetTheory.Internal.senv_update_sat_l I₀ (ModelTransfer.extensionality hN),
    previous_sat hN]
  rfl

private theorem localQuery_sat {n} (env : Env V n) (s : Frame n) (H f p c : Fin n) :
    Project.Formula.satisfies env (localQuery s H f p c) ↔
      LocalQuery hN (s.ground.map env.bound) (env.bound H) (env.bound f) (env.bound p) (env.bound c) := by
  simp only [localQuery,LocalQuery,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_disj_iff,SetTheory.Internal.sop_sat_l I₀,previous_sat hN,witnessAt_sat hN]
  rfl

private def atCode {n} (s : Frame n) (w pairs code f p : Fin n) : Project.Formula 1 n :=
  let t : Frame (n+5) := {s.up.up.up.up.up with program := 3}
  .existsE (.existsE (.existsE (.existsE (.existsE (.conj
    (SetTheory.Internal.sformula_m (𝒞 := conv) (.bound w.succ.succ.succ.succ.succ) (.bound code.succ.succ.succ.succ.succ)
      (.bound 4) (.bound 3) (.bound 2)) (.conj (historyAt t pairs.succ.succ.succ.succ.succ 4 1)
      (.conj (Project.Formula.orderedPairMem conv (.bound 2) .newest (.bound 3))
        (localQuery t 1 f.succ.succ.succ.succ.succ p.succ.succ.succ.succ.succ 0))))))))
derive_free_closed atCode

def programQuery {n} (s : Frame n) (w pairs : Fin n) : BinarySchema n where
  body := .existsE (.existsE (.existsE (.conj (conv.code (.bound 4) (.bound 2) (.bound 1))
    (.conj (padded conv w.succ.succ.succ.succ.succ s.up.up.up.up.up.ground.carrier
      (s.up.up.up.up.up.ground.params 1) 1 0)
      (atCode s.up.up.up.up.up w.succ.succ.succ.succ.succ pairs.succ.succ.succ.succ.succ 2 0 3)))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]

private def AtCode (g : GroundData (V).Domain) (w P R pairs code f p : (V).Domain) :=
  ∃ len F root H c, SetTheory.Internal.Sformula_d I₀ w code len F root ∧ History hN g P R F pairs len H ∧
    (V).PairMember I₀ root c F ∧ LocalQuery hN g H f p c

private theorem atCode_sat {n} (env : Env V n) (s : Frame n) (w pairs code f p : Fin n) :
    Project.Formula.satisfies env (atCode s w pairs code f p) ↔ AtCode hN (s.ground.map env.bound)
      (env.bound w) (env.bound s.conditions) (env.bound s.order) (env.bound pairs) (env.bound code)
      (env.bound f) (env.bound p) := by
  simp only [atCode,AtCode,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    SetTheory.Internal.sformula_sat_l I₀ (ModelTransfer.extensionality hN),historyAt_sat hN,
    Project.Formula.satisfies_orderedPairMem_iff I₀,localQuery_sat hN]
  rfl

private theorem programQuery_sat {n} (env : Env V n) (s : Frame n) (w pairs : Fin n) (a p : (V).Domain) :
    (programQuery s w pairs).denote env a p ↔ ∃ code u f, (I₀).Codes a code u ∧
      Padded I₀ (env.bound w) (env.bound s.ground.carrier) (env.bound (s.ground.params 1)) u f ∧
      AtCode hN (s.ground.map env.bound) (env.bound w) (env.bound s.conditions) (env.bound s.order)
        (env.bound pairs) code f p := by
  simp only [BinarySchema.denote,programQuery,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    (I₀).satisfies_code_iff,padded_sat I₀ (ModelTransfer.project_models_iff.mp hN),atCode_sat hN]
  rfl

private theorem query_at_input {n} (env : Env V n) (s : Frame n) (w pairs : Fin n) {code u f a len F root H c}
    (index : (I₀).Codes a code u)
    (pad : Padded I₀ (env.bound w) (env.bound s.ground.carrier) (env.bound (s.ground.params 1)) u f)
    (prog : SetTheory.Internal.Sformula_d I₀ (env.bound w) code len F root)
    (tab : History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) F (env.bound pairs) len H)
    (node : (V).PairMember I₀ root c F) (p : (V).Domain) :
    (programQuery s w pairs).denote env a p ↔ LocalQuery hN (s.ground.map env.bound) H f p c := by
  rw [programQuery_sat hN]
  constructor
  · rintro ⟨code',u',f',pair,pad',len',F',root',B,c',prog',tab',node',localHit⟩
    obtain ⟨rfl,rfl⟩ := (I₀).injective pair index
    obtain rfl := padded_unique I₀ (ModelTransfer.project_models_iff.mp hN) pad' pad
    obtain ⟨rfl,rfl,rfl⟩ := SetTheory.Internal.sformula_unique_l I₀ (ModelTransfer.extensionality hN) prog' prog
    obtain rfl := prog'.2.1.2.1.2.1.2 _ _ _ node' node
    let t : Frame (n+1) := {s.up with program := 0}
    obtain ⟨J,_,unique⟩ := history_exists_unique hN (env.push _) t pairs.succ prog'.2.1.2.1.1
    have same := (unique B tab').trans (unique H tab).symm
    exact same ▸ localHit
  · intro h
    exact ⟨code,u,f,index,pad,len,F,root,H,c,prog,tab,node,h⟩

/-- Restrict a generic for the parent to dense sets from its coded inner model. -/
theorem restrict_ground_filter {X L B E P R base G : (V).Domain}
    (inside : (V).MemberSubset L X) (sub : (V).MemberSubset P L)
    (edge : ∀ a, (V).mem a L → ∀ b, (V).mem b L → ((V).PairMember I₀ a b E ↔ (V).PairMember I₀ a b B))
    (filter : GenericThrough.GroundFilter I₀ X P R B base G) : GenericThrough.GroundFilter I₀ L P R E base G := by
  refine ⟨filter.1,filter.2.1,filter.2.2.1,filter.2.2.2.1,?_⟩
  intro A hA dense
  obtain ⟨p,hp,hit⟩ := filter.2.2.2.2 A (inside A hA) (by
    intro q hq
    obtain ⟨r,hr,rq,here⟩ := dense q hq
    exact ⟨r,hr,rq,(edge r (sub r hr) A hA).mp here⟩)
  exact ⟨p,hp,(edge p (sub p (filter.2.1 p hp)) A hA).mpr hit⟩

def ProgramDecisions {n} (env : Env V n) (s : Frame n) (w pairs : Fin n) (G : (V).Domain) :=
  ∀ code len F root H c f,
    SetTheory.Internal.Sformula_d I₀ (env.bound w) code len F root →
    History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) F (env.bound pairs) len H →
    (V).PairMember I₀ root c F → (V).IsSetFunctionFromTo I₀ f (env.bound w) (env.bound s.ground.carrier) →
    Eventually I₀ (env.bound w) f (env.bound (s.ground.params 1)) →
    Decides I₀ (env.bound s.conditions) (env.bound s.order) G (fun p => LocalQuery hN (s.ground.map env.bound) H f p c)

/-- The countable Henkin parent may supply the dense sets, while programs
and name assignments are still interpreted in its original forcing ground. -/
theorem actual_program_generic_over {n} (env : Env V n) (s : Frame n) (w pairs : Fin n) {X B J base}
    (hw : (V).IsOmega (env.bound w)) (countable : (V).IsSetInjectionFromTo I₀ J X (env.bound w))
    (inside : (V).MemberSubset (env.bound s.ground.carrier) X)
    (sub : (V).MemberSubset (env.bound s.conditions) (env.bound s.ground.carrier))
    (pre : GenericThrough.IsPre I₀ (env.bound s.conditions) (env.bound s.order))
    (start : (V).mem base (env.bound s.conditions)) :
    ∃ G, GenericThrough.GroundFilter I₀ X (env.bound s.conditions) (env.bound s.order) B base G ∧
      ProgramDecisions hN env s w pairs G := by
  let zf := ModelTransfer.project_models_iff.mp hN
  obtain ⟨C,S,K,G,codes,prefixes,blocks,filter,decides⟩ :=
    generic_for_programs I₀ zf hw countable (fun p hp => inside p (sub p hp)) pre start (programQuery s w pairs) env (E := B)
  refine ⟨G,filter,?_⟩
  intro code len F root H c f prog tab node hf eventual
  obtain ⟨u,hu,pad⟩ := prefix_for_assignment I₀ zf hw prefixes (hf.mono_target_l I₀ inside) eventual
  obtain ⟨a,key⟩ := (I₀).total code u
  have ak := (blocks a).mpr ⟨code,(codes code).mpr ⟨len,F,root,prog⟩,u,hu,key⟩
  have eqAt := query_at_input hN env s w pairs key ⟨hf,pad.2⟩ prog tab node
  obtain ⟨p,hp,yes|no⟩ := decides a ak
  · exact ⟨p,hp,Or.inl ((eqAt p).mp yes)⟩
  · exact ⟨p,hp,Or.inr (fun q hq qp y => no q hq qp ((eqAt q).mpr y))⟩

/-- One filter before the universal quantifiers over programs, rows and
assignments. Every finite update of the constant name assignment is covered. -/
theorem actual_program_generic {n} (env : Env V n) (s : Frame n) (w pairs : Fin n) {J}
    (hw : (V).IsOmega (env.bound w))
    (ground : (V).IsSetInjectionFromTo I₀ J (env.bound s.ground.carrier) (env.bound w))
    (sub : (V).MemberSubset (env.bound s.conditions) (env.bound s.ground.carrier))
    (pre : GenericThrough.IsPre I₀ (env.bound s.conditions) (env.bound s.order))
    (start : (V).mem (env.bound (s.ground.params 1)) (env.bound s.conditions)) :
    ∃ G, GenericThrough.GroundFilter I₀ (env.bound s.ground.carrier) (env.bound s.conditions)
      (env.bound s.order) (env.bound s.ground.relation) (env.bound (s.ground.params 1)) G ∧
      ∀ code len F root H c f,
        SetTheory.Internal.Sformula_d I₀ (env.bound w) code len F root →
        History hN (s.ground.map env.bound) (env.bound s.conditions) (env.bound s.order) F (env.bound pairs) len H →
        (V).PairMember I₀ root c F → (V).IsSetFunctionFromTo I₀ f (env.bound w) (env.bound s.ground.carrier) →
        Eventually I₀ (env.bound w) f (env.bound (s.ground.params 1)) →
        Decides I₀ (env.bound s.conditions) (env.bound s.order) G (fun p => LocalQuery hN (s.ground.map env.bound) H f p c) :=
  actual_program_generic_over hN env s w pairs hw ground (fun _ h => h) sub pre start


def eventualAt {n} (w f d : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound w) (Project.Formula.forallMem (.bound w.succ)
    (.imp (.neg (.mem .newest (.bound 1))) (Project.Formula.orderedPairMem conv .newest (.bound d.succ.succ) (.bound f.succ.succ))))
derive_free_closed eventualAt

theorem eventualAt_sat {n} (env : Env V n) (w f d : Fin n) :
    Project.Formula.satisfies env (eventualAt w f d) ↔ Eventually I₀ (env.bound w) (env.bound f) (env.bound d) := by
  simp only [eventualAt,Eventually,Tail,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff I₀]
  rfl

def decidesAt {n} (s : Frame n) (G H f c : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound G) (.disj (localQuery s.up H.succ f.succ 0 c.succ)
    (Project.Formula.forallMem (.bound s.up.conditions) (.imp
      (Project.Formula.orderedPairMem conv .newest (.bound 1) (.bound s.up.up.order))
      (.neg (localQuery s.up.up H.succ.succ f.succ.succ 0 c.succ.succ)))))
derive_free_closed decidesAt

theorem decidesAt_sat {n} (env : Env V n) (s : Frame n) (G H f c : Fin n) :
    Project.Formula.satisfies env (decidesAt s G H f c) ↔ Decides I₀ (env.bound s.conditions) (env.bound s.order)
      (env.bound G) (fun p => LocalQuery hN (s.ground.map env.bound) (env.bound H) (env.bound f) p (env.bound c)) := by
  simp only [decidesAt,Decides,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_disj_iff,
    Project.Formula.satisfies_orderedPairMem_iff I₀,localQuery_sat hN]
  rfl

private def allDecisions {n} (s : Frame n) (w pairs G : Fin n) : Project.Formula 1 n :=
  let up (i : Fin n) := i.succ.succ.succ.succ.succ.succ.succ
  let t : Frame (n+7) := {s.up.up.up.up.up.up.up with program := 4}
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE
    ([SetTheory.Internal.sformula_m (𝒞 := conv) (.bound (up w)) (.bound 6) (.bound 5) (.bound 4) (.bound 3),
      historyAt t (up pairs) 5 2,Project.Formula.orderedPairMem conv (.bound 3) (.bound 1) (.bound 4),
      Project.Formula.isFunctionFromTo conv .newest (.bound (up w)) (.bound t.ground.carrier),
      eventualAt (up w) 0 (t.ground.params 1)].foldr (.imp · ·) (decidesAt t (up G) 2 0 1))))))))
derive_free_closed allDecisions

def genericProgramSentence {n} (s : Frame n) (w pairs J : Fin n) : Project.Sentence where
  formula := Project.Formula.forallClosure n
    ([Project.Formula.isOmega (.bound w),Project.Formula.isInjectionFromTo conv (.bound J) (.bound s.ground.carrier) (.bound w),
      Project.Formula.subset (.bound s.conditions) (.bound s.ground.carrier),GenericThrough.preorder conv s.conditions s.order,
      .mem (.bound (s.ground.params 1)) (.bound s.conditions)].foldr (.imp · ·)
        (.existsE (.conj (GenericThrough.genericFilter conv s.up.ground.carrier s.up.ground.relation s.up.conditions s.up.order
          (s.up.ground.params 1) 0) (allDecisions s.up w.succ pairs.succ 0))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Project.Formula.isOmega,
    Project.Formula.isInjectionFromTo,Project.Formula.subset]

theorem program_generic_kernel {n} (s : Frame n) (w pairs J : Fin n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (genericProgramSentence s w pairs J)) := by
  apply ModelTransfer.derives
  intro N hN
  let I := KuratowskiZF.interpretation hN
  have zf := ModelTransfer.project_models_iff.mp hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) (genericProgramSentence s w pairs J)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : Env (Project.FirstOrderSemantics.reduct N) n := ⟨bound,free⟩
  simp only [List.foldr,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,
    Project.Formula.satisfies_isInjectionFromTo_iff I zf.1,Project.Formula.satisfies_subset_iff,
    GenericThrough.preorder_sat I,Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,GenericThrough.genericFilter_sat I]
  intro hw count sub pre base
  obtain ⟨G,hG,dec⟩ := actual_program_generic hN env s w pairs hw count sub pre base
  refine ⟨G,hG,?_⟩
  simp only [allDecisions,Project.Formula.satisfies_forall_iff,List.foldr,Project.Formula.satisfies_imp_iff,
    SetTheory.Internal.sformula_sat_l I zf.1,historyAt_sat hN,Project.Formula.satisfies_orderedPairMem_iff I,
    Project.Formula.satisfies_isFunctionFromTo_iff I zf.1,eventualAt_sat hN,decidesAt_sat hN]
  exact dec

end ActualRequests

end PPAC.Migration.ProgramRequests
