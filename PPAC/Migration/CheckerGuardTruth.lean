import PPAC.Migration.HenkinAssignedTruth
import PPAC.Migration.CheckerFilterEntries
import PPAC.Migration.CheckerSeparationCompiler

namespace PPAC.Migration.CheckerGuardTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal PureSyntaxQuotation HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations
open Project (fo_bound_context fo_bound_variable)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def idx {n} (j : Fin (fo_bound_context n).length) : Fin n :=
  ⟨j.val,by simpa only [fo_bound_context,List.length_replicate] using j.isLt⟩

private def pos {n} (j : Fin n) : Fin (fo_bound_context n).length :=
  ⟨j.val,by simpa only [fo_bound_context,List.length_replicate] using j.isLt⟩

private theorem place_vertex {n} (i : Fin n) : (fo_bound_variable i).index = i.val :=
  ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i) (fo_bound_variable (0 : Fin 1))

private def freeEnv {N : FirstOrder.Structure.{0,0,0,0} ℒ} {n} (v : Fin n → N.Carrier .set) :
    FirstOrder.Env N [] (fo_bound_context n) :=
  ⟨FirstOrder.Assignment.empty,fun {s} var => match s with | .set => v (idx ⟨var.index,var.index_lt_length⟩)⟩

private theorem source_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {n} (values : Fin n → N.Carrier .set) (body : Source.Formula n) :
    FirstOrder.Formula.satisfies (freeEnv values) (Syntax.formula (fun i => .fvar (fo_bound_variable i)) body) ↔
        Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values body := by
  let en : FirstOrder.Env N (fo_bound_context n) [] := ⟨(freeEnv values).freeVal,FirstOrder.Assignment.empty⟩
  let br : FirstOrder.VariableSubstitution ℒ [] (fo_bound_context n) [] := FirstOrder.VariableSubstitution.empty
  let fr : FirstOrder.VariableSubstitution ℒ (fo_bound_context n) (fo_bound_context n) [] := fun i => .bvar i
  let sub : FirstOrder.Substitution ℒ [] (fo_bound_context n) (fo_bound_context n) [] := .map br fr
  have pull : en.pullback sub = freeEnv values := by
    apply FirstOrder.Env.ext
    · intro s i
      exact nomatch i
    · intro s i
      rfl
  let roles (i : Fin n) : Syntax.Tm [] (fo_bound_context n) := .fvar (fo_bound_variable i)
  have mapped := FirstOrder.Formula.satisfies_substitute en sub (Syntax.formula roles body)
  change FirstOrder.Formula.satisfies en ((Syntax.formula roles body).substituteMapped br fr) ↔ _ at mapped
  rw [Syntax.substitute] at mapped
  change FirstOrder.Formula.satisfies en (Syntax.formula (fun i => .bvar (fo_bound_variable i)) body) ↔ _ at mapped
  rw [Syntax.old_formula,pull] at mapped
  have same : (fun i => en.boundVal (fo_bound_variable i)) = values := by
    funext i
    apply congrArg values
    exact Fin.ext (place_vertex i)
  exact mapped.symm.trans ((Translation.realizes_formula N fo_bound_variable en body).trans (by rw [same]; rfl))

include hM in
private theorem field_unique {w D j x y n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nj : Num (M := M) n j) (lx : Field (M := M) w D j x) (ly : Field (M := M) w D j y) : x = y := by
  let v := w ::: D ::: j ::: x ::: y ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  exact SourceInterpretation.read v (StructuralListFieldValues.unique zf 0 1 2 3 4 omega
    (SyntaxNumerals.range zf n 0 2 omega (.hyp ((num_at v n 2).mpr nj)))
    (.hyp ((field_at v 0 1 2 3).mpr lx)) (.hyp ((field_at v 0 1 2 4).mpr ly)))

include hM in
private theorem route {m} (v : Fin m → (V).Domain) (src dst : Nat) (w D L : Fin m) (t : (V).Domain)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (fromD : ∀ j, Num (M := M) src j → Field (M := M) (v w) (v D) j t)
    (toL : ∀ j, Num (M := M) dst j → Field (M := M) (v w) (v L) j t) :
    Source.Derives (SourceInterpretation.valuation (V).mem v) (ForcingAtomicMonoImages.route src dst w D L) := by
  apply Source.Derives.hyp
  intro i j y premise
  let e := Fin.lastCases (motive := fun _ => (V).Domain) y (Fin.lastCases (motive := fun _ => (V).Domain) j
    (Fin.lastCases (motive := fun _ => (V).Domain) i v))
  let r := @HornBinderSyntax.old m 3
  let s := @HornBinderSyntax.slot m 3
  have zero : s 0 = (Fin.last m).castSucc.castSucc := rfl
  have one : s 1 = (Fin.last (m+1)).castSucc := rfl
  have two : s 2 = Fin.last (m+2) := rfl
  have keep (k : Fin m) : e (r k) = v k := by simp only [e,r,HornBinderSyntax.old,Fin.lastCases_castSucc]
  have h0 : e (s 0) = i := by simp only [e,zero,Fin.lastCases_castSucc,Fin.lastCases_last]
  have h1 : e (s 1) = j := by simp only [e,one,Fin.lastCases_castSucc,Fin.lastCases_last]
  have h2 : e (s 2) = y := by simp only [e,two,Fin.lastCases_last]
  have ni := (num_at e src (s 0)).mp premise.1
  have nj := (num_at e dst (s 1)).mp premise.2.1
  have field := (field_at e (r w) (r D) (s 0) (s 2)).mp premise.2.2
  apply (field_at e (r w) (r L) (s 1) (s 2)).mpr
  simp only [keep,h0,h1,h2] at ni nj field ⊢
  obtain rfl := field_unique hM ow ni field (fromD i ni)
  exact toL j nj

/-- Compare the actual two-table run on the quoted template with its value
at the named elements. Both numerical tables may contain nonstandard terms. -/
theorem routed_at {n k g w z F H P T X E R K B ne b a f D S raw out}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (bd : Fin n → Fin g) (fr : Fin k → Fin g) (p : Fm (fo_bound_context n) (fo_bound_context k))
    (v : Fin g → {x // (V).mem x K}) (cs ts : Fin g → (V).Domain)
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i) ∧ (V).PairMember I (cs i) (v i).val E)
    (na : Num (M := M) n a) (nf : Num (M := M) k f)
    (left : ∀ i j, Num (M := M) i.val j → Field (M := M) w D j (ts (bd i)))
    (right : ∀ i j, Num (M := M) i.val j → Field (M := M) w S j (ts (fr i)))
    (quoted : HenkinAxioms.Quoted (M := M) p w raw) (mix : Mixed (M := M) w D S a f z b raw out) :
    (V).PairMember I b out T ↔ FirstOrder.Formula.satisfies (freeEnv (N := CodedMembership.onCode hM K B ne) v)
      (ForcingAtomicMonoImages.routedQuote bd fr p) := by
  let N := CodedMembership.onCode hM K B ne
  let wide := ForcingAtomicMonoImages.routedQuote bd fr p
  have bw := (HenkinRebase.natural_fields hM (HenkinMixedHeads.typed mix)).1
  obtain ⟨width,U,L,args⟩ := HenkinNameValuation.make hM (fo_bound_context g) d.omega d.zero d.zero_mem bw
    (ts ∘ idx) (fun i => HenkinAtoms.name_typed hM d.omega d.zero_mem bw (names (idx i)).1 (names (idx i)).2.1)
  obtain ⟨code,qc,tc⟩ := HenkinInstantiation.quotation hM wide d.omega (show Num (M := M) 0 z from d.zero) args.width
  obtain ⟨value,mc,_⟩ := HenkinInstantiation.output hM d.omega args.boundTable args.freeTable tc
  let e := w ::: z ::: b ::: a ::: f ::: width ::: U ::: L ::: D ::: S ::: raw ::: code ::: out ::: value ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem e
  have widthNum : Num (M := M) g width := by simpa only [fo_bound_context,List.length_replicate] using args.width
  have hzero : Source.Derives Γ (OmegaSyntax.empty 1) := .hyp d.zero
  have equal : value = out := SourceInterpretation.read e (ForcingAtomicMonoImages.compare_at_flat_assignment
    (SourceInterpretation.zf hM e) bd fr p (w := 0) (z := 1) (b := 2) (a := 3) (f := 4) (width := 5)
    (emptyArgs := 6) (flat := 7) (D := 8) (S := 9) (raw := 10) (code := 11) (result := 12) (value := 13)
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr d.omega)) hzero
    (.hyp ((num_at e _ 3).mpr na)) (.hyp ((num_at e _ 4).mpr nf)) (.hyp ((num_at e _ 5).mpr widthNum))
    (fun i => route hM e _ _ 0 8 7 (ts (bd i)) d.omega (left i) (args.lookup (pos (bd i))))
    (fun i => route hM e _ _ 0 9 7 (ts (fr i)) d.omega (right i) (args.lookup (pos (fr i))))
    (.hyp ((HenkinAxioms.quote_at e _ 0 10).mpr quoted)) (.hyp ((HenkinAxioms.quote_at e _ 0 11).mpr qc))
    (.hyp ((mixed_at e 0 8 9 3 4 1 2 10 12).mpr mix)) (.hyp ((mixed_at e 0 6 7 1 5 1 2 11 13).mpr mc)))
  rw [← equal]
  apply HenkinAssignedTruth.at_names hM d quot qf reach wide (freeEnv (N := N) v) (cs ∘ idx) (ts ∘ idx) args
    (fun i => ⟨(names (idx i)).1,(names (idx i)).2.1⟩) _ ⟨code,qc,mc⟩
  intro s i
  cases s
  exact (names _).2.2

private abbrev boundSlot (i : Fin 3) : Fin 45 := Fin.natAdd 42 i
private abbrev freeSlot (i : Fin 42) : Fin 45 := i.castAdd 3

private theorem guard_routed (order : Source.Formula 42) :
    ForcingAtomicMonoImages.routedQuote boundSlot freeSlot (ForcingSchemaSeparation.guardQuote order) =
      Syntax.formula (fun i => .fvar (fo_bound_variable i)) (ForcingSeparationConstructible.guardBody order) := by
  rw [ForcingSeparationConstructible.guard_quote_eq,ForcingAtomicMonoImages.routed_formula]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => Fin.lastCases ?_ (fun u => ?_) t) j) i
  · rfl
  · rfl
  · rfl
  · simp only [ForcingSeparationConstructible.guardRoles,Fin.lastCases_castSucc,FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at]
    rfl

/-- A field may use any permanent name in the element's equality class. -/
def NamedTable {n} (w E b L : (V).Domain) (values : Fin n → (V).Domain) :=
  ∀ i, ∃ c t, (V).mem c w ∧ NameTerm (M := M) w c b t ∧ (V).PairMember I c (values i) E ∧
    ∀ j, Num (M := M) i.val j → Field (M := M) w L j t

private theorem witnesses {n w E b L values} (h : NamedTable hM (n := n) w E b L values) :
    ∃ cs ts : Fin n → (V).Domain, (∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i) ∧
      (V).PairMember I (cs i) (values i) E) ∧ ∀ i j, Num (M := M) i.val j → Field (M := M) w L j (ts i) := by
  classical
  let cs := fun i => (h i).choose
  let ts := fun i => (h i).choose_spec.choose
  have data i := (h i).choose_spec.choose_spec
  exact ⟨cs,ts,fun i => ⟨(data i).1,(data i).2.1,(data i).2.2.1⟩,fun i => (data i).2.2.2⟩

/-- The two original numerical argument tables and their actual result. -/
def Query (w z E H a raw b out : (V).Domain) (values : Fin 45 → (V).Domain) :=
  Reached hM H b ∧ ∃ f D S, Num (M := M) 42 f ∧ NamedTable hM w E b D (values ∘ boundSlot) ∧
    NamedTable hM w E b S (values ∘ freeSlot) ∧ Mixed (M := M) w D S a f z b raw out

/-- Evaluate a two-table instance of a fixed source formula in the coded
ground. The source arities are standard, while the entries and scope are
arbitrary elements of the model's omega. -/
theorem source_tables {n k w z F H P T X E R K B ne a f b D S raw out}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (p : Fm (fo_bound_context n) (fo_bound_context k)) (body : Source.Formula (k+n))
    (layout : ForcingAtomicMonoImages.routedQuote (Fin.natAdd k) (Fin.castAdd n) p =
      Syntax.formula (fun i => .fvar (fo_bound_variable i)) body)
    (v : Fin (k+n) → {x // (V).mem x K}) (na : Num (M := M) n a) (nf : Num (M := M) k f)
    (left : NamedTable hM w E b D (fun i => (v (Fin.natAdd k i)).val))
    (right : NamedTable hM w E b S (fun i => (v (i.castAdd n)).val))
    (source : HenkinAxioms.Quoted (M := M) p w raw) (mix : Mixed (M := M) w D S a f z b raw out) :
    (V).PairMember I b out T ↔ Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem v body := by
  classical
  obtain ⟨cb,tb,nb,lb⟩ := witnesses hM left
  obtain ⟨cf,tf,nt,lf⟩ := witnesses hM right
  let cs := Fin.addCases (motive := fun _ => (V).Domain) cf cb
  let ts := Fin.addCases (motive := fun _ => (V).Domain) tf tb
  have names (i : Fin (k+n)) : (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i) ∧ (V).PairMember I (cs i) (v i).val E := by
    refine Fin.addCases (m := k) (n := n) (fun j => ?_) (fun j => ?_) i
    · simpa only [cs,ts,Fin.addCases_left] using nt j
    · simpa only [cs,ts,Fin.addCases_right] using nb j
  have result := routed_at hM (ne := ne) d quot qf reach (Fin.natAdd k) (Fin.castAdd n) p v cs ts names
    na nf (fun i j nj => by simpa only [ts,Fin.addCases_right] using lb i j nj)
    (fun i j nj => by simpa only [ts,Fin.addCases_left] using lf i j nj) source mix
  rw [layout] at result
  exact result.trans (source_at (N := CodedMembership.onCode hM K B ne) v body)

private theorem guard_truth {w z F H P T X E R K B ne a raw b out}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (order : Source.Formula 42)
    (v : Fin 45 → {x // (V).mem x K}) (three : Num (M := M) 3 a)
    (source : HenkinAxioms.Quoted (M := M) (ForcingSchemaSeparation.guardQuote order) w raw)
    (query : Query hM w z E H a raw b out (fun i => (v i).val)) :
    (V).PairMember I b out T ↔ Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem v (ForcingSeparationConstructible.guardBody order) := by
  obtain ⟨reach,f,D,S,nf,left,right,mix⟩ := query
  exact source_tables hM d quot qf reach _ _ (guard_routed order) v three nf left right source mix

include hM in
private theorem finite_scope {w z} (ow : (V).IsOmega w) (zw : (V).mem z w)
    {n : Nat} (cs : Fin n → (V).Domain) (nat : ∀ i, (V).mem (cs i) w) :
    ∃ b, (V).mem b w ∧ ∀ i, (V).mem (cs i) b := by
  induction n with
  | zero => exact ⟨z,zw,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨b,bw,below⟩ := ih (fun i => cs i.succ) (fun i => nat i.succ)
    let zf := ModelTransfer.project_models_iff.mp hM
    obtain ⟨a,sa,aw⟩ := ow.1.2 (cs 0) (nat 0)
    have ca := (sa (cs 0)).mpr (Or.inr fun _ => Iff.rfl)
    rcases (ow.isOrdinal zf).wellOrder.linear.compare b bw a aw with eq | lt | gt
    · exact ⟨a,aw,Fin.cases ca (fun i => (eq _).mp (below i))⟩
    · exact ⟨a,aw,Fin.cases ca (fun i => (ow.members_areOrdinals zf a aw).transitive b lt _ (below i))⟩
    · exact ⟨b,bw,Fin.cases ((ow.members_areOrdinals zf b bw).transitive a gt _ ca) below⟩

private theorem guard_query {w z F H P T X E R K B a raw base seed}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (initial : (V).PairMember I z base H)
    (label : HenkinTrajectory.Label (M := M) base z z seed) (order : Source.Formula 42)
    (v : Fin 45 → {x // (V).mem x K}) (three : Num (M := M) 3 a)
    (quoted : HenkinAxioms.Quoted (M := M) (ForcingSchemaSeparation.guardQuote order) w raw) :
    ∃ b out, Query hM w z E H a raw b out (fun i => (v i).val) := by
  classical
  let cs := fun i => (v i).val
  have valid (i : Fin 45) := ((quot.names _).mp (v i).property).1
  have nat (i : Fin 45) : (V).mem (cs i) w := ((d.names _).mp (valid i)).1
  obtain ⟨b,bw,below⟩ := finite_scope hM (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega) d.zero_mem cs nat
  let ts := fun i => (HenkinAtoms.name_exists hM d.omega bw (below i)).choose
  have named i : NameTerm (M := M) w (cs i) b (ts i) := (HenkinAtoms.name_exists hM d.omega bw (below i)).choose_spec
  have terms (i : Fin 45) := HenkinAtoms.name_typed hM d.omega d.zero_mem bw (nat i) (named i)
  obtain ⟨f,_,nf⟩ := HenkinAssignment.numeral hM 42 d.omega
  obtain ⟨D,dt,dl⟩ := arguments hM d.omega d.zero_mem bw three (ts ∘ boundSlot) (fun i => terms (boundSlot i))
  obtain ⟨S,st,sl⟩ := arguments hM d.omega d.zero_mem bw nf (ts ∘ freeSlot) (fun i => terms (freeSlot i))
  let e := w ::: a ::: f ::: raw ::: Fin.elim0
  let p := ForcingSchemaSeparation.guardQuote order
  have tr := PureQuotationFormulaTyping.formula_type (SourceInterpretation.zf hM e) p 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr d.omega)) (.hyp ((num_at e _ 1).mpr three))
    (.hyp ((num_at e _ 2).mpr nf)) (.hyp ((HenkinAxioms.quote_at e p 0 3).mpr quoted))
  obtain ⟨out,run,_⟩ := HenkinInstantiation.output hM d.omega dt st ((HenkinRebase.typed_at e 0 1 2 3).mp (SourceInterpretation.read e tr))
  exact ⟨b,out,HenkinGroundTruth.all_scopes hM d qf initial label b bw,f,D,S,nf,
    fun i => ⟨_,_,nat _,named _,HenkinCongruence.refl hM d (valid _),dl i⟩,
    fun i => ⟨_,_,nat _,named _,HenkinCongruence.refl hM d (valid _),sl i⟩,run⟩

/-- The raw guard and its bound width are the witnesses extracted from this
very checker entry, at the source row used to build the target filter. -/
theorem generated_source {order names w z cert n src sw mat count width pred nodes}
    (g : CheckerSeparationCompiler.Generated (M := M) order names w z cert n src sw mat count width pred nodes) :
    Num (M := M) 3 (nodes 4) ∧ HenkinAxioms.Quoted (M := M) (ForcingSchemaSeparation.guardQuote order) w (nodes 6) := by
  obtain ⟨F,J,_,_,e,keep,_,_,_,_,u,past,row,_,_,_,layout⟩ := g
  let r := @HornBinderSyntax.old 6 11
  let s := @HornBinderSyntax.old 17 12
  let y := @HornBinderSyntax.slot 17 12
  obtain ⟨_,_,_,_,_,three,_,raw,_⟩ := row
  have a := (num_at u 3 (y 4)).mp three
  have b := (HenkinAxioms.quote_at u (ForcingSchemaSeparation.guardQuote order) (s (r 2)) (y 6)).mp raw
  have hw : u (s (r 2)) = w := (past _).trans (keep 2)
  rw [hw] at b
  have h4 : u (y 4) = nodes 4 := congrFun layout 4
  have h6 : u (y 6) = nodes 6 := congrFun layout 6
  exact ⟨h4 ▸ a,h6 ▸ b⟩

open SymmetricQuotient

abbrev inputs {D : Type} (params : Fin 40 → D) (parent child cond pair : D) : Fin 45 → D :=
  appendValue pair (appendValue cond (appendValue child (appendValue parent (appendValue (params 33) params))))

/-- At every candidate pair this is the truth value of the original guard
under every direct query at representatives of the supplied two coordinates. -/
def GuardQueries (w z E H T K B : (V).Domain) (g : GroundData (V).Domain) (parent width raw : (V).Domain) :=
  ∀ child p a, CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent child p a →
  ∀ x q, (V).mem x K → (V).mem q K →
    let values := inputs g.params parent x q a
    (∃ b out, Query hM w z E H width raw b out values) ∧
      ∀ b out, Query hM w z E H width raw b out values → ((V).PairMember I b out T ↔
        x = child ∧ q = p ∧ inGround hM g (appendValue p (appendValue parent (appendValue child g.params))) (atomicBody false))

theorem at_pair {w z F H P T X E R K B base seed cert n src sw mat count width pred nodes}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (initial : (V).PairMember I z base H)
    (label : HenkinTrajectory.Label (M := M) base z z seed) (g : GroundData (V).Domain) (parent : (V).Domain)
    (origin : CheckerSeparationCompiler.Generated (M := M) ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z cert n src sw mat count width pred nodes) :
    GuardQueries hM w z E H T K B g parent (nodes 4) (nodes 6) := by
  obtain ⟨three,raw⟩ := generated_source origin
  intro child p a atPoint x q hx hq
  obtain ⟨ne,ps,agrees,hp,ha,test⟩ := atPoint
  let v := inputs ps ⟨parent,hp⟩ ⟨x,hx⟩ ⟨q,hq⟩ ⟨a,ha⟩
  have ids : (fun i => (v i).val) = inputs g.params parent x q a := by
    simp only [v,inputs,appendValue,mapLast,agrees]
  obtain ⟨b,out,existsQuery⟩ := guard_query hM d quot qf initial label ForcingTargetTheory.constructibleOrder v three raw
  refine ⟨⟨b,out,ids ▸ existsQuery⟩,?_⟩
  intro b out atNames
  have read : (V).PairMember I b out T ↔ CheckerFilterEntries.ParentGuard (B := B) hM systemOrder ne ps
      ⟨parent,hp⟩ ⟨x,hx⟩ ⟨q,hq⟩ ⟨a,ha⟩ :=
    guard_truth hM (ne := ne) d quot qf ForcingTargetTheory.constructibleOrder v three raw (ids.symm ▸ atNames)
  exact read.trans (test ⟨x,hx⟩ ⟨q,hq⟩)


end PPAC.Migration.CheckerGuardTruth
