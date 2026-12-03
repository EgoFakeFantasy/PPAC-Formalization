import PPAC.Migration.CheckerQuotient

namespace PPAC.Migration.CheckerRowDensity
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional InternalForcingTable InternalQuotientTruth SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

def DenseBelow (P R p : (V).Domain) (test : (V).Domain → Prop) :=
  ∀ q, (V).mem q P → (V).PairMember I q p R → ∃ r, (V).mem r P ∧ (V).PairMember I r q R ∧ test r

/-- The actual truth set is unchanged by passing to dense extensions below p. -/
def Conditions (P R space Y : (V).Domain) :=
  ∀ f, (V).mem f space → ∀ p, (V).mem p P →
    (∀ q, (V).mem q P → (V).PairMember I q p R → (V).PairMember I f p Y → (V).PairMember I f q Y) ∧
    ((V).PairMember I f p Y ↔ DenseBelow hM P R p (fun q => (V).PairMember I f q Y))

private theorem atomic {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) {P R p} (poset : Poset hM g P R)
    (eq : Bool) (a b : {x // (V).mem x g.carrier}) (hp : (V).mem p P)
    (dense : DenseBelow hM P R p (RawAtom hM g eq a.val b.val)) : RawAtom hM g eq a.val b.val p := by
  let N := codedGround hM g ⟨g.params 1,ok 1⟩
  let ps := groundParameters g ok
  have h := (poset.1 p).mp hp
  let x : N.Carrier .set := ⟨p,h.1⟩
  have test : ForcingAtomicBasic.Dense (M := N) eq systemOrder ps (ps 33) a b x := by
    intro q hq le
    have legal := (poset.1 q.val).mpr ⟨q.property,hq⟩
    obtain ⟨r,hr,rq,good⟩ := dense q.val legal ((poset.2 q.val p).mpr ⟨legal,hp,(below_correct hM g ok q x).mpr le⟩)
    have cond := (poset.1 r).mp hr
    let y : N.Carrier .set := ⟨r,cond.1⟩
    exact ⟨y,cond.2,(below_correct hM g ok y q).mp (((poset.2 r q.val).mp rq).2.2),(atomic_on_name hM g ok eq a b y).mp good⟩
  apply (atomic_on_name hM g ok eq a b x).mpr
  cases eq
  · exact ForcingAtomicBasic.mem_of_dense zf (core_preorder zf ps core) h.2 test
  · exact ForcingAtomicBasic.eq_of_dense zf (core_preorder zf ps core) h.2 test

/-- Density at every original program row, including nonstandard rows. Only
the atomic clauses use the ground model. NOR and existential rows use the
stored instructions and the existing monotonicity of their children. -/
private theorem at_row {g : GroundData (V).Domain} {w len F H P R f p row}
    (ow : (V).IsOmega w) (program : SetTheory.Internal.Sfm_d I w len F)
    (pre : GenericThrough.IsPre I P R) (down : ∀ eq, AtomicDown hM g P R eq)
    (atoms : ∀ eq (x y : {a // (V).mem a g.carrier}), ∀ p, (V).mem p P →
      DenseBelow hM P R p (RawAtom hM g eq x.val y.val) → RawAtom hM g eq x.val y.val p)
    (read : ReadsAt hM g P R F H f) (fn : (V).IsSetFunctionFromTo I f w g.carrier)
    (hr : (V).mem row len) (hp : (V).mem p P)
    (dense : DenseBelow hM P R p (ForcesRow hM H row f)) : ForcesRow hM H row f p := by
  obtain ⟨c,rc⟩ := (program.2.1.2.2 row).mp hr
  have leaf (eq : Bool) {i j} (hi : (V).mem i w) (hj : (V).mem j w)
      (atP : ∀ q, (V).mem q P → (ForcesRow hM H row f q ↔ AtomValue hM g eq f q i j)) : ForcesRow hM H row f p := by
    obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
    obtain ⟨y,hy,jy⟩ := fn.2.2 j hj
    apply (atP p hp).mpr
    refine ⟨x,y,ix,jy,atoms eq ⟨x,hx⟩ ⟨y,hy⟩ p hp ?_⟩
    intro q hq qp
    obtain ⟨r,rr,rq,h⟩ := dense q hq qp
    obtain ⟨a,b,ia,jb,hit⟩ := (atP r rr).mp h
    obtain rfl := fn.1.2 _ _ _ ia ix
    obtain rfl := fn.1.2 _ _ _ jb jy
    exact ⟨r,rr,rq,hit⟩
  rcases program.2.2 row c rc with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,_,_⟩
  · exact leaf false hi hj (fun _ h => read h rc 0 op)
  · exact leaf true hi hj (fun _ h => read h rc 1 op)
  · apply (read hp rc 2 op).mpr
    intro q hq qp either
    obtain ⟨r,good,rq,hit⟩ := dense q hq qp
    have veto := (read good rc 2 op).mp hit r good (pre.1 r good)
    have inherited {k} (ik : (V).mem k row) (before : ForcesRow hM H k f q) : ForcesRow hM H k f r :=
      history_mono hM pre down program read fn ((ow.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) len program.1).transitive row hr k ik)
        hq good rq before
    exact either.elim (fun l => veto (Or.inl (inherited hi l))) (fun b => veto (Or.inr (inherited hj b)))
  · apply (read hp rc 3 op).mpr
    intro q hq qp
    obtain ⟨s,hs,sq,hit⟩ := dense q hq qp
    obtain ⟨r,hr,rs,witness⟩ := (read hs rc 3 op).mp hit s hs (pre.1 s hs)
    exact ⟨r,hr,pre.2 r s q hr hs hq rs sq,witness⟩

theorem matrix {g : GroundData (V).Domain} {w z width n E P R Y} (ow : (V).IsOmega w)
    (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) (poset : Poset hM g P R)
    (space : (V).IsFunctionSpace I E w g.carrier) (hist : CheckerQuotient.MatrixHistory hM g w z width n E P R Y) :
    Conditions hM P R E Y := by
  obtain ⟨e,_,_,_,_,_,pairs,H,program,domain,history,root,_⟩ := hist
  have pre := poset_preorder hM ok zf core poset
  intro f hf p hp
  let read : ReadsAt hM g P R (e.v (e.prog.output 2)) H f :=
    fun hq rc k op => history_row_equation hM program.2.1 history domain hf hq rc k op
  have down := down_on_core hM g ok zf core poset
  have same (q) : (V).PairMember I f q Y ↔ ForcesRow hM H (e.v (e.prog.output 3)) f q :=
    ⟨fun h => ⟨Y,root,h⟩,fun ⟨S,other,hit⟩ => history.1.2.1.2 _ _ _ other root ▸ hit⟩
  have mono {t q} (ht : (V).mem t P) (hq : (V).mem q P) (qt : (V).PairMember I q t R) (hit : (V).PairMember I f t Y) :=
    (same q).mpr (history_mono hM pre down program.2.1 read ((space f).mp hf) program.2.2 ht hq qt ((same t).mp hit))
  refine ⟨fun _ hq qp hit => mono hp hq qp hit,⟨fun hit q hq qp => ⟨q,hq,pre.1 q hq,mono hp hq qp hit⟩,?_⟩⟩
  intro dense
  apply (same p).mpr
  apply at_row hM ow program.2.1 pre down (fun eq a b _ cond h => atomic hM ok zf core poset eq a b cond h)
    read ((space f).mp hf) program.2.2 hp
  intro q hq qp
  obtain ⟨r,hr,rq,hit⟩ := dense q hq qp
  exact ⟨r,hr,rq,(same r).mp hit⟩

open ProgramRequests CheckerProgram

/-- A quotient of the fixed forcing ground which interprets every original
program. The name and condition spaces are fixed when the filter varies. -/
structure GenericQuotient (g : GroundData (V).Domain) (w P R E pairs : (V).Domain) where
  filter : (V).Domain
  carrier : (V).Domain
  membership : (V).Domain
  code : (V).Domain
  assignments : (V).Domain
  generic : GenericThrough.GroundFilter I g.carrier P R g.relation (g.params 1) filter
  model : SetTheory.Internal.Smdl_d I code carrier membership
  space : (V).IsFunctionSpace I assignments w carrier
  named : NamedQuotient hM {g with filter := filter} carrier membership
  codes : AllCodes hM {g with filter := filter} w P R E pairs code assignments

/-- The same constructible ground supplies a detecting quotient through
every condition of the original forcing poset. -/
theorem quotients_through {m} (env : SetTheory.Env V m) (g : Ground m)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (ground : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨_,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters (g.map env.bound) inside))
    {w J X B P R E pairs} (hw : (V).IsOmega w) (index : (V).IsSetInjectionFromTo I J X w)
    (inc : (V).MemberSubset (env.bound g.carrier) X)
    (edge : ∀ a, (V).mem a (env.bound g.carrier) → ∀ b, (V).mem b (env.bound g.carrier) →
      ((V).PairMember I a b (env.bound g.relation) ↔ (V).PairMember I a b B))
    (pos : Poset hM (g.map env.bound) P R) (ns : (V).IsFunctionSpace I E w (env.bound g.carrier))
    (prod : (V).IsCartesianProduct I pairs E P) :
    ∀ p, (V).mem p P → ∃ s : GenericQuotient hM (g.map env.bound) w P R E pairs, (V).mem p s.filter := by
  intro p hp
  obtain ⟨G,Q,S,c,T,_,_,through,_,_,gf,_,_,model,space,_,_,_,_,named,_,codes⟩ :=
    model_through_condition hM env g inside ground core hw index inc edge pos ns prod p hp
  exact ⟨⟨G,Q,S,c,T,gf,model,space,named,codes⟩,through⟩

/-- Quantification over symmetric quotients at the proposed condition.
The value of each parameter in a quotient is its actual class there. -/
def AtCondition (g : GroundData (V).Domain) (w z b n P R E pairs f p : (V).Domain) :=
  ∀ s : GenericQuotient hM g w P R E pairs, (V).mem p s.filter →
    ∀ t, (V).mem t s.assignments → AssignmentReps hM {g with filter := s.filter} f t →
      Read (M := M) true w z b z n s.code t

theorem class_at_filter {m} (env : SetTheory.Env V m) (g : Ground m) {w P R E pairs f}
    (s : GenericQuotient hM (g.map env.bound) w P R E pairs)
    (fn : (V).IsSetFunctionFromTo I f w (env.bound g.carrier))
    (hs : ∀ i a, (V).PairMember I i a f → isHS hM (g.map env.bound) a) :
    ∃ t, (V).mem t s.assignments ∧ AssignmentReps hM {(g.map env.bound) with filter := s.filter} f t := by
  obtain ⟨t,tf,rep⟩ := CheckerQuotient.class_assignment hM (env.push s.filter) (g.up.useFilter 0) fn hs s.named
  exact ⟨t,(s.space t).mpr tf,rep⟩

private theorem refine_hit {g : GroundData (V).Domain} {w P R E pairs f p Y}
    (s : GenericQuotient hM g w P R E pairs) (regular : Conditions hM P R E Y)
    (hf : (V).mem f E) (hp : (V).mem p s.filter) (hit : ∃ a, (V).mem a s.filter ∧ (V).PairMember I f a Y) :
    ∃ r, (V).mem r P ∧ (V).PairMember I r p R ∧ (V).PairMember I f r Y := by
  obtain ⟨a,inG,yes⟩ := hit
  obtain ⟨r,hr,rp,ra⟩ := s.generic.2.2.2.1 p hp a inG
  have good := s.generic.2.1 r hr
  exact ⟨r,good,rp,(regular f hf a (s.generic.2.1 a inG)).1 r good ra yes⟩

/-- A point of an internal matrix's actual row is detected by the checked
reading in all symmetric quotients through that point. For the reverse
direction a missing regular-open value has an extension disjoint from the
row; build the original quotient through precisely that extension. -/
theorem at_condition {m} (env : SetTheory.Env V m) (g : Ground m) {w z b n P R E pairs Y f p}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n)
    (hist : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z b n E P R Y)
    (regular : Conditions hM P R E Y)
    (all : ∀ q, (V).mem q P → ∃ s : GenericQuotient hM (g.map env.bound) w P R E pairs, (V).mem q s.filter)
    (ns : (V).IsFunctionSpace I E w (env.bound g.carrier)) (prod : (V).IsCartesianProduct I pairs E P)
    (hf : (V).mem f E) (tail : Eventually I w f (env.bound (g.params 1)))
    (hs : ∀ i a, (V).PairMember I i a f → isHS hM (g.map env.bound) a) (hp : (V).mem p P) :
    (V).PairMember I f p Y ↔ AtCondition hM (g.map env.bound) w z b n P R E pairs f p := by
  constructor
  · intro yes s atP t ht rep
    exact (hist.at_filter hM ow ez typed prod s.model s.space s.codes hf tail ht rep).mpr ⟨p,atP,yes⟩
  · intro valid
    apply (regular f hf p hp).2.mpr
    intro q hq qp
    obtain ⟨s,through⟩ := all q hq
    have inFilter := s.generic.2.2.1 q through p hp qp
    obtain ⟨t,ht,rep⟩ := class_at_filter hM env g s ((ns f).mp hf) hs
    exact refine_hit hM s regular hf through
      ((hist.at_filter hM ow ez typed prod s.model s.space s.codes hf tail ht rep).mp (valid s inFilter t ht rep))

/-- Arbitrary internally coded conjuncts meet at the condition itself. -/
theorem conjunction_at_condition {g : GroundData (V).Domain} {w z b n x y P R E pairs f p}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : HenkinBinary.Head (M := M) 0 w x y n) :
    AtCondition hM g w z b n P R E pairs f p ↔
      AtCondition hM g w z b x P R E pairs f p ∧ AtCondition hM g w z b y P R E pairs f p := by
  have point (s : GenericQuotient hM g w P R E pairs) {t} (ht : (V).mem t s.assignments) :=
    CheckerQuotient.binary_reading hM 0 ow ez typed head s.model ((s.space t).mp ht)
  exact ⟨fun both => ⟨fun s h t ht rep => ((point s ht).mp (both s h t ht rep)).1,
      fun s h t ht rep => ((point s ht).mp (both s h t ht rep)).2⟩,
    fun ⟨left,right⟩ s h t ht rep => (point s ht).mpr ⟨left s h t ht rep,right s h t ht rep⟩⟩

/-- The checked negation excludes the body's row at every stronger
condition on the same assignment. -/
theorem negation_at_condition {m} (env : SetTheory.Env V m) (g : Ground m)
    {w z b n x P R E pairs Y X f p}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (tx : HenkinRebase.Typed (M := M) w b z x)
    (head : CheckerQuotient.NegationHead (M := M) w x n)
    (parent : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z b n E P R Y)
    (child : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z b x E P R X)
    (parentReg : Conditions hM P R E Y) (childReg : Conditions hM P R E X)
    (all : ∀ q, (V).mem q P → ∃ s : GenericQuotient hM (g.map env.bound) w P R E pairs, (V).mem q s.filter)
    (ns : (V).IsFunctionSpace I E w (env.bound g.carrier)) (prod : (V).IsCartesianProduct I pairs E P)
    (hf : (V).mem f E) (tail : Eventually I w f (env.bound (g.params 1)))
    (hs : ∀ i a, (V).PairMember I i a f → isHS hM (g.map env.bound) a) (hp : (V).mem p P) :
    (V).PairMember I f p Y ↔ ∀ q, (V).mem q P → (V).PairMember I q p R → ¬ (V).PairMember I f q X := by
  have det := at_condition hM env g ow ez typed parent parentReg all ns prod hf tail hs hp
  refine det.trans ⟨?_,?_⟩
  · intro valid q hq qp hit
    obtain ⟨s,through⟩ := all q hq
    obtain ⟨t,ht,rep⟩ := class_at_filter hM env g s ((ns f).mp hf) hs
    have no := (CheckerQuotient.negation_reading hM ow ez typed head s.model ((s.space t).mp ht)).mp
      (valid s (s.generic.2.2.1 q through p hp qp) t ht rep)
    exact no ((child.at_filter hM ow ez tx prod s.model s.space s.codes hf tail ht rep).mpr ⟨q,through,hit⟩)
  · intro veto s through t ht rep
    apply (CheckerQuotient.negation_reading hM ow ez typed head s.model ((s.space t).mp ht)).mpr
    intro yes
    obtain ⟨q,hq,qp,hit⟩ := refine_hit hM s childReg hf through
      ((child.at_filter hM ow ez tx prod s.model s.space s.codes hf tail ht rep).mp yes)
    exact veto q hq qp hit

/-- The checked existential forces a dense set of extensions with a
hereditarily symmetric witness. Both rows are the original matrices at
their original widths, including internally nonstandard binders. -/
theorem existential_at_condition {m} (env : SetTheory.Env V m) (g : Ground m)
    {w z b next n x P R E pairs Y X f p}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (succ : (V).SuccessorOf next b)
    (head : HenkinExistential.Head (M := M) w x n)
    (parent : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z b n E P R Y)
    (child : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z next x E P R X)
    (parentReg : Conditions hM P R E Y) (childReg : Conditions hM P R E X)
    (all : ∀ q, (V).mem q P → ∃ s : GenericQuotient hM (g.map env.bound) w P R E pairs, (V).mem q s.filter)
    (ns : (V).IsFunctionSpace I E w (env.bound g.carrier)) (prod : (V).IsCartesianProduct I pairs E P)
    (hf : (V).mem f E) (tail : Eventually I w f (env.bound (g.params 1)))
    (hs : ∀ i a, (V).PairMember I i a f → isHS hM (g.map env.bound) a) (hp : (V).mem p P) :
    (V).PairMember I f p Y ↔ DenseBelow hM P R p (fun r =>
      ∃ a, (V).mem a (env.bound g.carrier) ∧ isHS hM (g.map env.bound) a ∧
        ∃ u, SetTheory.Internal.Senv_update_d I f b a u ∧ (V).PairMember I u r X) := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let v := HenkinAtoms.cons w (HenkinAtoms.cons b (HenkinAtoms.cons z (HenkinAtoms.cons n Fin.elim0)))
  have bw : (V).mem b w := SourceInterpretation.read v (Source.Derives.conjL (Source.Derives.conjR (Internal.FormulaCodeProperties.guards
    0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)))))
  have tx := HenkinQuotientTruth.quantified_body_type hM false ow succ head typed
  have fn := (ns f).mp hf
  constructor
  · intro forced q hq qp
    obtain ⟨s,through⟩ := all q hq
    obtain ⟨t,ht,rep⟩ := class_at_filter hM env g s fn hs
    have yes := (parent.at_filter hM ow ez typed prod s.model s.space s.codes hf tail ht rep).mpr
      ⟨p,s.generic.2.2.1 q through p hp qp,forced⟩
    obtain ⟨C,t',inQ,tc,read⟩ := (CheckerQuotient.exists_reading hM ow ez typed succ head s.model ((s.space t).mp ht)).mp yes
    obtain ⟨a,inL,sym,ac⟩ := (s.named.carrier C).mp inQ
    obtain ⟨u,ua,uf⟩ := SetTheory.Internal.senv_update_exists_l I zf fn bw inL
    have hu := (ns u).mpr uf
    have both := update_reps hM _ rep sym ac ua tc
    have hit := (child.at_filter hM ow ez tx prod s.model s.space s.codes hu (eventually_update I zf hw bw tail ua)
      ((s.space t').mpr (tc.function_l I ((s.space t).mp ht) bw inQ)) both).mp read
    obtain ⟨r,hr,rq,atR⟩ := refine_hit hM s childReg hu through hit
    exact ⟨r,hr,rq,a,inL,sym,u,ua,atR⟩
  · intro dense
    apply (parentReg f hf p hp).2.mpr
    intro q hq qp
    obtain ⟨r,hr,rq,a,inL,sym,u,ua,atR⟩ := dense q hq qp
    obtain ⟨s,through⟩ := all r hr
    obtain ⟨t,ht,rep⟩ := class_at_filter hM env g s fn hs
    obtain ⟨C,ac⟩ := s.named.classes a
    have inQ := (s.named.carrier C).mpr ⟨a,inL,sym,ac⟩
    obtain ⟨t',tc,tf⟩ := SetTheory.Internal.senv_update_exists_l I zf ((s.space t).mp ht) bw inQ
    have both := update_reps hM _ rep sym ac ua tc
    have read := (child.at_filter hM ow ez tx prod s.model s.space s.codes ((ns u).mpr (ua.function_l I fn bw inL))
      (eventually_update I zf hw bw tail ua) ((s.space t').mpr tf) both).mpr ⟨r,through,atR⟩
    have yes := (CheckerQuotient.exists_reading hM ow ez typed succ head s.model ((s.space t).mp ht)).mpr ⟨C,t',inQ,tc,read⟩
    exact refine_hit hM s parentReg hf (s.generic.2.2.1 r through q hq rq)
      ((parent.at_filter hM ow ez typed prod s.model s.space s.codes hf tail ht rep).mp yes)

/-- Every symmetric ground name can occupy the universal binder. The
body is forced at the original condition for each such update. -/
theorem universal_at_condition {m} (env : SetTheory.Env V m) (g : Ground m)
    {w z b next n x P R E pairs Y X f p}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (succ : (V).SuccessorOf next b)
    (head : HenkinExistential.Quantified (M := M) true w x n)
    (parent : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z b n E P R Y)
    (child : CheckerQuotient.MatrixHistory hM (g.map env.bound) w z next x E P R X)
    (parentReg : Conditions hM P R E Y) (childReg : Conditions hM P R E X)
    (all : ∀ q, (V).mem q P → ∃ s : GenericQuotient hM (g.map env.bound) w P R E pairs, (V).mem q s.filter)
    (ns : (V).IsFunctionSpace I E w (env.bound g.carrier)) (prod : (V).IsCartesianProduct I pairs E P)
    (hf : (V).mem f E) (tail : Eventually I w f (env.bound (g.params 1)))
    (hs : ∀ i a, (V).PairMember I i a f → isHS hM (g.map env.bound) a) (hp : (V).mem p P) :
    (V).PairMember I f p Y ↔ ∀ a, (V).mem a (env.bound g.carrier) → isHS hM (g.map env.bound) a →
      ∀ u, SetTheory.Internal.Senv_update_d I f b a u → (V).PairMember I u p X := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let v := HenkinAtoms.cons w (HenkinAtoms.cons b (HenkinAtoms.cons z (HenkinAtoms.cons n Fin.elim0)))
  have bw : (V).mem b w := SourceInterpretation.read v (Source.Derives.conjL (Source.Derives.conjR (Internal.FormulaCodeProperties.guards
    0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)))))
  have tx := HenkinQuotientTruth.quantified_body_type hM true ow succ head typed
  have fn := (ns f).mp hf
  apply (at_condition hM env g ow ez typed parent parentReg all ns prod hf tail hs hp).trans
  constructor
  · intro valid a ha sym u ua
    have hu := (ns u).mpr (ua.function_l I fn bw ha)
    apply (childReg u hu p hp).2.mpr
    intro q hq qp
    obtain ⟨s,through⟩ := all q hq
    obtain ⟨t,ht,rep⟩ := class_at_filter hM env g s fn hs
    obtain ⟨C,ac⟩ := s.named.classes a
    have inQ := (s.named.carrier C).mpr ⟨a,ha,sym,ac⟩
    obtain ⟨t',tc,tf⟩ := SetTheory.Internal.senv_update_exists_l I zf ((s.space t).mp ht) bw inQ
    have yes := (CheckerQuotient.universal_reading hM ow ez typed succ head s.model ((s.space t).mp ht)).mp
      (valid s (s.generic.2.2.1 q through p hp qp) t ht rep) C t' inQ tc
    exact refine_hit hM s childReg hu through ((child.at_filter hM ow ez tx prod s.model s.space s.codes hu
      (eventually_update I zf hw bw tail ua) ((s.space t').mpr tf) (update_reps hM _ rep sym ac ua tc)).mp yes)
  · intro each s through t ht rep
    apply (CheckerQuotient.universal_reading hM ow ez typed succ head s.model ((s.space t).mp ht)).mpr
    intro C t' inQ tc
    obtain ⟨a,ha,sym,ac⟩ := (s.named.carrier C).mp inQ
    obtain ⟨u,ua,uf⟩ := SetTheory.Internal.senv_update_exists_l I zf fn bw ha
    exact (child.at_filter hM ow ez tx prod s.model s.space s.codes ((ns u).mpr uf) (eventually_update I zf hw bw tail ua)
      ((s.space t').mpr (tc.function_l I ((s.space t).mp ht) bw inQ)) (update_reps hM _ rep sym ac ua tc)).mpr
      ⟨p,through,each a ha sym u ua⟩

end PPAC.Migration.CheckerRowDensity
