import PPAC.Migration.CheckerSeparation
import PPAC.Migration.GroundRowLanguage

namespace PPAC.Migration.CheckerRowTrace
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional CheckerUnaryQuery GroundRowLanguage
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
abbrev groundModel (data : CheckerUnaryQuery.Frame (Project.FirstOrderSemantics.reduct M).Domain)
    (first : {x // (Project.FirstOrderSemantics.reduct M).mem x data.ground}) :=
  CodedConstructibleGround.onCode hM data.ground data.member ⟨first.val,first.property⟩

variable (s : CheckerUnaryQuery.Frame (Project.FirstOrderSemantics.reduct M).Domain)
  (seed : {x // (Project.FirstOrderSemantics.reduct M).mem x s.ground})
local notation "N" => groundModel hM s seed
set_option maxHeartbeats 1600000
local notation "G" => Project.FirstOrderSemantics.reduct N
local infixr:65 " ::: " => HenkinAtoms.cons
variable (zfL : FirstOrder.Theory.Models (groundModel hM s seed) nativeZF) (alg : CheckerSeparation.TraceAlgebra hM s seed)

def OnTuple {n} (test : (Fin n → (N).Carrier .set) → Prop) :=
  ∃ χ, Coded hM s χ ∧ ∀ (v : Fin n → (N).Carrier .set) (t : (N).Carrier .set), Packed N v t → (Accepted hM s χ t.val ↔ test v)

theorem OnTuple.congr {n} {a b : (Fin n → (N).Carrier .set) → Prop} (ha : OnTuple hM s seed a) (same : ∀ v, a v ↔ b v) :
    OnTuple hM s seed b := by
  obtain ⟨χ,ok,atχ⟩ := ha
  exact ⟨χ,ok,fun v t pack => (atχ v t pack).trans (same v)⟩

include alg zfL in
private theorem project {χ} (rel : Source.Formula 2) (h : Coded hM s χ) :
    ∃ ψ, Coded hM s ψ ∧ ∀ x : (N).Carrier .set, Accepted hM s ψ x.val ↔
      ∃ y : (N).Carrier .set, Source.Formula.Realize (G).mem (y ::: x ::: Fin.elim0) rel ∧ Accepted hM s χ y.val := by
  obtain ⟨ψ,hψ,spec⟩ := alg.project (relation rel) h
  exact ⟨ψ,hψ,fun x => (spec x).trans (exists_congr (fun y => and_congr (relation_at zfL _ rel x y) Iff.rfl))⟩

include alg zfL in
theorem OnTuple.source {n} (p : Source.Formula n) :
    OnTuple hM s seed (fun v => Source.Formula.Realize (G).mem v p) := by
  obtain ⟨χ,ok,all⟩ := alg.top
  obtain ⟨ψ,hψ,spec⟩ := project hM s seed zfL alg (fixed p) ok
  refine ⟨ψ,hψ,fun v t pack => (spec t).trans ?_⟩
  exact ⟨fun ⟨y,yes,_⟩ => (fixed_at p pack y).mp yes,fun yes => ⟨seed,(fixed_at p pack seed).mpr yes,all seed⟩⟩

include alg zfL in
theorem OnTuple.column {n χ} (i : Fin n) (h : Coded hM s χ) :
    OnTuple hM s seed (fun v => Accepted hM s χ (v i).val) := by
  obtain ⟨ψ,hψ,spec⟩ := project hM s seed zfL alg (field n i (1 : Fin 2) 0) h
  refine ⟨ψ,hψ,fun v t pack => (spec t).trans ?_⟩
  have eq (y : (N).Carrier .set) := field_at v (y ::: t ::: Fin.elim0) (1 : Fin 2) 0 pack i
  refine ⟨?_,fun yes => ⟨v i,(eq _).mpr rfl,yes⟩⟩
  rintro ⟨y,atI,yes⟩
  have same : y = v i := (eq y).mp atI
  exact Eq.mp (congrArg (fun t : (N).Carrier .set => Accepted hM s χ t.val) same) yes

include alg in
theorem OnTuple.neg {n} {p : (Fin n → (N).Carrier .set) → Prop} (h : OnTuple hM s seed p) :
    OnTuple hM s seed (fun v => ¬ p v) := by
  obtain ⟨χ,hχ,old⟩ := h
  obtain ⟨ψ,hψ,spec⟩ := alg.complement hχ
  exact ⟨ψ,hψ,fun v t pack => (spec t).trans (not_congr (old v t pack))⟩

include alg in
theorem OnTuple.and {n} {a b : (Fin n → (N).Carrier .set) → Prop} (ha : OnTuple hM s seed a) (hb : OnTuple hM s seed b) :
    OnTuple hM s seed (fun v => a v ∧ b v) := by
  obtain ⟨χ,hχ,first⟩ := ha
  obtain ⟨τ,hτ,second⟩ := hb
  obtain ⟨ψ,hψ,spec⟩ := alg.inter hχ hτ
  exact ⟨ψ,hψ,fun v t pack => (spec t).trans (and_congr (first v t pack) (second v t pack))⟩

include alg zfL in
theorem OnTuple.existsE {n} {p : (Fin (n+1) → (N).Carrier .set) → Prop} (h : OnTuple hM s seed p) :
    OnTuple hM s seed (fun v => ∃ x : (N).Carrier .set, p (Fin.lastCases x v)) := by
  obtain ⟨χ,hχ,old⟩ := h
  obtain ⟨ψ,hψ,spec⟩ := project hM s seed zfL alg pushRel hχ
  refine ⟨ψ,hψ,fun v t pack => (spec t).trans ?_⟩
  constructor
  · rintro ⟨y,edge,yes⟩
    obtain ⟨x,code⟩ := (push_at t y).mp edge
    exact ⟨x,(old _ _ (pack.push code)).mp yes⟩
  · rintro ⟨x,yes⟩
    obtain ⟨y,code⟩ := KuratowskiZF.exists_code zfL x t
    exact ⟨y,(push_at t y).mpr ⟨x,code⟩,(old _ _ (pack.push code)).mpr yes⟩

include alg zfL in
/-- Relativized formulas can query a child row on any specified tuple of
arguments, keeping the one actual checker code for that child. -/
theorem OnTuple.applied {n m χ} (cols : Fin n → Fin m) (hχ : Coded hM s χ) :
    OnTuple hM s seed (fun v => ∃ t : (N).Carrier .set, Packed N (v ∘ cols) t ∧ Accepted hM s χ t.val) := by
  let k := Fin.last m
  let r := fun i => (cols i).castSucc
  have form := OnTuple.source hM s seed zfL alg (layout n r k)
  have decode : OnTuple hM s seed (fun e : Fin (m+1) → (N).Carrier .set => Packed N (e ∘ r) (e k)) :=
    OnTuple.congr hM s seed form (fun e => layout_at e n r k)
  have both := OnTuple.and hM s seed alg decode (OnTuple.column hM s seed zfL alg k hχ)
  apply OnTuple.congr hM s seed (OnTuple.existsE hM s seed zfL alg both)
  intro v
  apply exists_congr
  intro t
  have same : Fin.lastCases t v ∘ r = v ∘ cols := by
    funext i
    change Fin.lastCases t v (cols i).castSucc = v (cols i)
    exact Fin.lastCases_castSucc (cols i)
  simp only [k,Fin.lastCases_last,same]

include alg zfL in
/-- Package all fixed parameters of one instruction, including its children's
parameters, in one ground set. Only this one set is kept by the induction. -/
theorem specialize {n k} {test : (Fin (n+k) → (N).Carrier .set) → Prop}
    (ps : Fin k → (N).Carrier .set) (h : OnTuple hM s seed test) :
    ∃ (param : (N).Carrier .set) (χ : (V).Domain), Coded hM s χ ∧ ∀ (v : Fin n → (N).Carrier .set) (t : (N).Carrier .set),
      Packed N (Fin.lastCases param v) t → (Accepted hM s χ t.val ↔ test (extend v k ps)) := by
  obtain ⟨param,packed⟩ := pack_exists zfL seed ps
  obtain ⟨raw,hraw,seen⟩ := h
  obtain ⟨χ,hχ,atχ⟩ := project hM s seed zfL alg (flatten k) hraw
  refine ⟨param,χ,hχ,?_⟩
  intro v t tuple
  obtain ⟨base,code,prior⟩ := tuple
  simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at code prior
  apply (atχ t).trans
  constructor
  · rintro ⟨y,link,yes⟩
    obtain ⟨a,b,other,append⟩ := (flatten_at k t y).mp link
    have eq := PureKuratowski.code_injective other code
    rw [eq.1,eq.2] at append
    exact (seen _ y (Appends.packed prior packed append)).mp yes
  · intro yes
    obtain ⟨y,append⟩ := Appends.total zfL packed base
    exact ⟨y,(flatten_at k t y).mpr ⟨param,base,code,append⟩,(seen _ y (Appends.packed prior packed append)).mpr yes⟩

/-- Representation of one row of the original numerical forcing table, for
all assignments on the ambient omega and all conditions in the same poset. -/
def Row (index E P H r : (V).Domain) := ∃ (param : (N).Carrier .set) (χ : (V).Domain), Coded hM s χ ∧
  ∀ f, (V).mem f E → ∀ tab : (N).Carrier .set,
    ConstructibleAssignmentCode.Tracks hM (R := s.member) (ne := ⟨seed.val,seed.property⟩) s.w index f tab →
    ∀ p : (N).Carrier .set, (V).mem p.val P → ∀ t : (N).Carrier .set,
      Packed N (Fin.lastCases param (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) t →
        (Accepted hM s χ t.val ↔ InternalForcingTable.ForcesRow hM H r f p.val)

private def sectionBody : Project.UnarySchema 3 := ⟨.existsE (.existsE
  (.conj (PureKuratowskiProject.code (.bound 1) (.bound 2) (.bound 5)) (.conj
    (PureKuratowskiProject.code .newest (.bound 4) (.bound 1)) (.mem .newest (.bound 3))))),
  by simp -implicitDefEqProofs [PureKuratowskiProject.code,Definitional.Formula.FreeClosed]⟩

include alg zfL in
/-- Restrict a formula in one varying object and any fixed ground parameters
to a particular set of L. The result belongs to that same L. -/
theorem cut {k} {test : (Fin (1+k) → (N).Carrier .set) → Prop} (ps : Fin k → (N).Carrier .set) (h : OnTuple hM s seed test)
    (U : (N).Carrier .set) : ∃ C : (N).Carrier .set, ∀ x : (N).Carrier .set, (G).mem x C ↔
      (G).mem x U ∧ test (extend (fun _ : Fin 1 => x) k ps) := by
  let J := KuratowskiZF.interpretation zfL
  let model := ModelTransfer.project_models_iff.mp zfL
  obtain ⟨param,χ,ok,read⟩ := specialize hM s seed zfL alg (n := 1) ps h
  obtain ⟨bottom,atBottom⟩ := KP.exists_singleton (ZF.modelsKP model) seed
  obtain ⟨A,atA⟩ := ZF.exists_cartesianProduct model J U bottom
  obtain ⟨labels,atLabels⟩ := KP.exists_singleton (ZF.modelsKP model) param
  obtain ⟨B,atB⟩ := ZF.exists_cartesianProduct model J labels A
  obtain ⟨D,dl,truth⟩ := ok.2.2 B.val B.property
  let inner : (N).Carrier .set := ⟨D,dl⟩
  let env : Env G 3 := ((⟨fun _ => seed,fun _ => seed⟩ : Env G 1).push param).push inner
  obtain ⟨C,atC⟩ := ZF.separation_exists_d model sectionBody env U
  refine ⟨C,?_⟩
  intro x
  have fields : Project.Formula.satisfies (env.push x) sectionBody.body ↔
      ∃ t v : (N).Carrier .set, PureKuratowski.Code N t x seed ∧ PureKuratowski.Code N v param t ∧ (G).mem v inner := by
    simp only [sectionBody,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,KuratowskiZF.code_correct zfL,Project.Formula.satisfies_mem_iff]
    rfl
  apply (atC x).trans (and_congr_right fun xu => fields.trans ?_)
  have seen (t v : (N).Carrier .set) (leaf : PureKuratowski.Code N t x seed) (node : PureKuratowski.Code N v param t) :
      (G).mem v inner ↔ test (extend (fun _ : Fin 1 => x) k ps) := by
    have inA := (atA t).mpr ⟨x,xu,seed,(atBottom seed).mpr rfl,leaf⟩
    have inB := (atB v).mpr ⟨param,(atLabels param).mpr rfl,t,inA,node⟩
    have tp : Packed N (fun _ : Fin 1 => x) t := ⟨seed,leaf,True.intro⟩
    exact (truth v.val v.property).trans ((and_iff_right inB).trans (read _ v (tp.push node)))
  constructor
  · rintro ⟨t,v,leaf,node,yes⟩
    exact (seen t v leaf node).mp yes
  · intro yes
    obtain ⟨t,leaf⟩ := KuratowskiZF.exists_code zfL x seed
    obtain ⟨v,node⟩ := KuratowskiZF.exists_code zfL param t
    exact ⟨t,v,leaf,node,(seen t v leaf node).mpr yes⟩

open SymmetricQuotient InternalForcingTable
attribute [local irreducible] SymmetricQuotient.atomicBody SymmetricQuotient.hsBody ForcingProductSymmetry.orderFormula
  CheckerUnaryQuery.Coded CheckerUnaryQuery.Accepted

def system (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set) : GroundData (V).Domain :=
  ⟨s.ground,s.member,filtered,fun i => (ps i).val⟩

private theorem system_values {n} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (v : Fin n → (N).Carrier .set) (φ : Source.Formula n) : inGround hM (system hM s seed filtered ps) (fun i => (v i).val) φ ↔
      Source.Formula.Realize (G).mem v φ :=
  valueOnCarrier (fun x => (V).mem x s.ground) (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y s.member) v φ

theorem raw_atom_at (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (eq : Bool) (a b p : (N).Carrier .set) :
    InternalQuotientTruth.RawAtom hM (system hM s seed filtered ps) eq a.val b.val p.val ↔
    Source.Formula.Realize (G).mem (appendValue p (appendValue b (appendValue a ps))) (atomicBody eq) := by
  let val := @Subtype.val _ (fun x => (V).mem x s.ground)
  have lift : (fun i => ((appendValue p (appendValue b (appendValue a ps))) i).val) =
      appendValue p.val (appendValue b.val (appendValue a.val (fun k => (ps k).val))) :=
    (mapLast val p _).trans (congrArg (appendValue p.val) ((mapLast val b _).trans (congrArg (appendValue b.val) (mapLast val a ps))))
  have bridge := system_values hM s seed filtered ps (appendValue p (appendValue b (appendValue a ps))) (atomicBody eq)
  rw [lift] at bridge
  exact bridge

private def atomAt {m} (eq : Bool) (ps : Fin 40 → Fin m) (tab cond i j : Fin m) : Source.Formula m :=
  let a := (Fin.last m).castSucc
  let b := Fin.last (m+1)
  let up (t : Fin m) := t.castSucc.castSucc
  .ex (.ex ((Source.SetLanguage.edge (up tab) (up i) a).conj ((Source.SetLanguage.edge (up tab) (up j) b).conj
    ((atomicBody eq).rename (appendValue (up cond) (appendValue b (appendValue a (fun l => up (ps l)))))))))

private theorem atom_at {m} (v : Fin m → (N).Carrier .set) (eq : Bool) (ps : Fin 40 → Fin m) (tab cond i j : Fin m) :
    Source.Formula.Realize (G).mem v (atomAt eq ps tab cond i j) ↔
      ∃ a b : (N).Carrier .set, PureKuratowski.PairMember N (v i) a (v tab) ∧ PureKuratowski.PairMember N (v j) b (v tab) ∧
        Source.Formula.Realize (G).mem (appendValue (v cond) (appendValue b (appendValue a (v ∘ ps)))) (atomicBody eq) := by
  simp only [atomAt,Source.Formula.Realize,KuratowskiZF.source_edge,DefinableMinimaChoice.realize_rename,Function.comp_def,appendValue,mapLast,
    Fin.lastCases_castSucc,Fin.lastCases_last]
  rfl

include alg zfL in
theorem atom {index W E P H r i j} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (eq : Bool) (iw : (V).mem i s.w) (jw : (V).mem j s.w) (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W index)
    (space : (V).IsFunctionSpace (KuratowskiZF.interpretation hM) E s.w s.ground)
    (clause : ∀ f, (V).mem f E → ∀ p : (N).Carrier .set, (V).mem p.val P →
      (ForcesRow hM H r f p.val ↔ AtomValue hM (system hM s seed filtered ps) eq f p.val i j)) : Row hM s seed index E P H r := by
  obtain ⟨u,ul,iu⟩ := idx.1.2.2 i iw
  obtain ⟨v,vl,jv⟩ := idx.1.2.2 j jw
  let ix : (N).Carrier .set := ⟨u,ul⟩
  let jy : (N).Carrier .set := ⟨v,vl⟩
  let args : Fin 42 → (N).Carrier .set := appendValue jy (appendValue ix ps)
  let old := @Internal.HornBinderSyntax.old 2 42
  let col := @Internal.HornBinderSyntax.slot 2 42
  let gps := fun l : Fin 40 => col l.castSucc.castSucc
  let left := col (Fin.last 40).castSucc
  let right := col (Fin.last 41)
  let φ := atomAt eq gps (old 0) (old 1) left right
  obtain ⟨param,χ,ok,read⟩ := specialize hM s seed zfL alg (n := 2) args (OnTuple.source hM s seed zfL alg φ)
  refine ⟨param,χ,ok,?_⟩
  intro f hf tab tracks p hp t packed
  let vals : Fin 2 → (N).Carrier .set := tab ::: p ::: Fin.elim0
  let e := extend vals 42 args
  have ps_eq : e ∘ gps = ps := by
    funext l
    simp only [Function.comp_def,e,gps,col,extend_slot,args,appendValue,Fin.lastCases_castSucc]
  have sides := atom_at hM s seed e eq gps (old 0) (old 1) left right
  simp only [e,old,left,right,col,extend_old,extend_slot,ps_eq,args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last] at sides
  apply (read vals t packed).trans (sides.trans (Iff.trans ?_ (clause f hf p hp).symm))
  have law (a b : (N).Carrier .set) := raw_atom_at hM s seed filtered ps eq a b p
  constructor
  · rintro ⟨a,b,ai,bj,hit⟩
    exact ⟨a.val,b.val,(tracks i iw ix a iu).mp ai,(tracks j jw jy b jv).mp bj,(law a b).mpr hit⟩
  · rintro ⟨a,b,ai,bj,hit⟩
    have fn := (space f).mp hf
    obtain ⟨a',al,atI⟩ := fn.2.2 i iw
    obtain ⟨b',bl,atJ⟩ := fn.2.2 j jw
    have ea := fn.1.2 i _ _ ai atI
    have eb := fn.1.2 j _ _ bj atJ
    subst a'
    subst b'
    let A : (N).Carrier .set := ⟨a,al⟩
    let B : (N).Carrier .set := ⟨b,bl⟩
    exact ⟨A,B,(tracks i iw ix A iu).mpr ai,(tracks j jw jy B jv).mpr bj,(law A B).mp hit⟩

def Child (χ : (V).Domain) (param tab p : (N).Carrier .set) :=
  ∃ t : (N).Carrier .set, Packed N (Fin.lastCases param (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) t ∧ Accepted hM s χ t.val

include alg zfL in
theorem OnTuple.child {m χ} (param tab cond : Fin m) (ok : Coded hM s χ) :
    OnTuple hM s seed (fun v => Child hM s seed χ (v param) (v tab) (v cond)) := by
  let cols : Fin 3 → Fin m := tab ::: cond ::: param ::: Fin.elim0
  apply OnTuple.congr hM s seed (OnTuple.applied hM s seed zfL alg cols ok)
  intro v
  have eq : v ∘ cols = (Fin.lastCases (v param) (v tab ::: v cond ::: Fin.elim0) : Fin 3 → (N).Carrier .set) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => l.elim0) k) j) i
  simp only [Child,eq]

include alg in
theorem OnTuple.or {n} {a b : (Fin n → (N).Carrier .set) → Prop} (ha : OnTuple hM s seed a) (hb : OnTuple hM s seed b) :
    OnTuple hM s seed (fun v => a v ∨ b v) := by
  apply OnTuple.congr hM s seed (OnTuple.neg hM s seed alg (OnTuple.and hM s seed alg (OnTuple.neg hM s seed alg ha) (OnTuple.neg hM s seed alg hb)))
  intro v
  exact ⟨fun no => Classical.byContradiction fun h => no ⟨fun x => h (Or.inl x),fun y => h (Or.inr y)⟩,
    fun yes both => yes.elim both.1 both.2⟩

def Below (ps : Fin 40 → (N).Carrier .set) (q p : (N).Carrier .set) := (G).mem q (ps 33) ∧
  Source.Formula.Realize (G).mem (appendValue p (appendValue q ps)) systemOrder

private theorem below_at {P R} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (pos : Poset hM (system hM s seed filtered ps) P R) (q p : (N).Carrier .set) (hp : (V).mem p.val P) :
    Below hM s seed ps q p ↔ (V).mem q.val P ∧ (V).PairMember (KuratowskiZF.interpretation hM) q.val p.val R := by
  have law : below hM (system hM s seed filtered ps) q.val p.val ↔
      Source.Formula.Realize (G).mem (appendValue p (appendValue q ps)) systemOrder := by
    let val := @Subtype.val _ (fun x => (V).mem x s.ground)
    have lift : (fun i => ((appendValue p (appendValue q ps)) i).val) = appendValue p.val (appendValue q.val (fun k => (ps k).val)) :=
      (mapLast val p _).trans (congrArg (appendValue p.val) (mapLast val q ps))
    have read := system_values hM s seed filtered ps (appendValue p (appendValue q ps)) systemOrder
    rw [lift] at read
    exact read
  constructor
  · rintro ⟨hq,edge⟩
    have valid := (pos.1 q.val).mpr ⟨q.property,hq⟩
    exact ⟨valid,(pos.2 _ _).mpr ⟨valid,hp,law.mpr edge⟩⟩
  · rintro ⟨hq,edge⟩
    exact ⟨((pos.1 q.val).mp hq).2,law.mp ((pos.2 _ _).mp edge).2.2⟩

include alg zfL in
private theorem OnTuple.below {m} (ps : Fin 40 → Fin m) (q p : Fin m) :
    OnTuple hM s seed (fun v => Below hM s seed (v ∘ ps) (v q) (v p)) := by
  let form := (Source.Formula.mem q (ps 33)).conj (systemOrder.rename (appendValue p (appendValue q ps)))
  apply OnTuple.congr hM s seed (OnTuple.source hM s seed zfL alg form)
  intro v
  simp only [form,Below,Source.Formula.Realize,DefinableMinimaChoice.realize_rename,Function.comp_def,appendValue,mapLast]

include alg zfL in
private theorem OnTuple.nor {m χ τ} (ps : Fin 40 → Fin m) (tab p a b : Fin m) (hχ : Coded hM s χ) (hτ : Coded hM s τ) :
    OnTuple hM s seed (fun v => ¬ ∃ q : (N).Carrier .set, Below hM s seed (v ∘ ps) q (v p) ∧
      (Child hM s seed χ (v a) (v tab) q ∨ Child hM s seed τ (v b) (v tab) q)) := by
  let q := Fin.last m
  have first := OnTuple.child hM s seed zfL alg a.castSucc tab.castSucc q hχ
  have second := OnTuple.child hM s seed zfL alg b.castSucc tab.castSucc q hτ
  have order := OnTuple.below hM s seed zfL alg (fun i => (ps i).castSucc) q p.castSucc
  have hit := OnTuple.and hM s seed alg order (OnTuple.or hM s seed alg first second)
  apply OnTuple.congr hM s seed (OnTuple.neg hM s seed alg (OnTuple.existsE hM s seed zfL alg hit))
  intro v
  apply not_congr
  apply exists_congr
  intro y
  simp only [q,Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last]

include zfL in
private theorem child_at {param χ tab p} {test : Prop}
    (read : ∀ t : (N).Carrier .set, Packed N (Fin.lastCases param (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) t →
      (Accepted hM s χ t.val ↔ test)) : Child hM s seed χ param tab p ↔ test := by
  constructor
  · rintro ⟨t,pack,yes⟩
    exact (read t pack).mp yes
  · intro yes
    obtain ⟨t,pack⟩ := pack_exists zfL seed (Fin.lastCases param (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set)
    exact ⟨t,pack,(read t pack).mpr yes⟩

include alg zfL in
theorem nor {index E P R H r i j} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (pos : Poset hM (system hM s seed filtered ps) P R) (ci : Row hM s seed index E P H i) (cj : Row hM s seed index E P H j)
    (clause : ∀ f, (V).mem f E → ∀ p : (N).Carrier .set, (V).mem p.val P →
      (ForcesRow hM H r f p.val ↔ RowClause hM (system hM s seed filtered ps) P R H f p.val i j 2)) : Row hM s seed index E P H r := by
  obtain ⟨a,χ,hχ,atI⟩ := ci
  obtain ⟨b,τ,hτ,atJ⟩ := cj
  let ps' : Fin 42 → (N).Carrier .set := appendValue b (appendValue a ps)
  let old := @Internal.HornBinderSyntax.old 2 42
  let col := @Internal.HornBinderSyntax.slot 2 42
  let gps := fun l : Fin 40 => col l.castSucc.castSucc
  have represented := OnTuple.nor hM s seed zfL alg gps (old 0) (old 1) (col (Fin.last 40).castSucc) (col (Fin.last 41)) hχ hτ
  obtain ⟨label,code,ok,read⟩ := specialize hM s seed zfL alg (n := 2) ps' represented
  refine ⟨label,code,ok,?_⟩
  intro f hf tab tracks p hp t packed
  let v : Fin 2 → (N).Carrier .set := tab ::: p ::: Fin.elim0
  have gps_eq : extend v 42 ps' ∘ gps = ps := by
    funext l
    simp only [Function.comp_def,gps,col,extend_slot,ps',appendValue,Fin.lastCases_castSucc]
  have out := read v t packed
  simp only [old,col,extend_old,extend_slot,gps_eq,ps',appendValue,Fin.lastCases_last,Fin.lastCases_castSucc] at out
  apply out.trans (Iff.trans ?_ (clause f hf p hp).symm)
  have sub (q : (N).Carrier .set) (hq : (V).mem q.val P) := or_congr
    (child_at hM s seed zfL (atI f hf tab tracks q hq)) (child_at hM s seed zfL (atJ f hf tab tracks q hq))
  constructor
  · intro no q hq qp yes
    let y : (N).Carrier .set := ⟨q,((pos.1 q).mp hq).1⟩
    exact no ⟨y,(below_at hM s seed filtered ps pos y p hp).mpr ⟨hq,qp⟩,(sub y hq).mpr yes⟩
  · intro no hit
    obtain ⟨q,le,yes⟩ := hit
    obtain ⟨hq,qp⟩ := (below_at hM s seed filtered ps pos q p hp).mp le
    exact no q.val hq qp ((sub q hq).mp yes)

def GroundHS (ps : Fin 40 → (N).Carrier .set) (x : (N).Carrier .set) :=
  Source.Formula.Realize (G).mem (appendValue x ps) hsBody

private theorem hs_at (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (x : (N).Carrier .set) :
    isHS hM (system hM s seed filtered ps) x.val ↔ GroundHS hM s seed ps x := by
  have read := system_values hM s seed filtered ps (appendValue x ps) hsBody
  have lift := mapLast (@Subtype.val _ (fun z => (V).mem z s.ground)) x ps
  rw [show (fun i => ((appendValue x ps) i).val) = _ from lift] at read
  exact read

include alg zfL in
private theorem OnTuple.hs {m} (ps : Fin 40 → Fin m) (x : Fin m) :
    OnTuple hM s seed (fun v => GroundHS hM s seed (v ∘ ps) (v x)) := by
  apply OnTuple.congr hM s seed (OnTuple.source hM s seed zfL alg (hsBody.rename (appendValue x ps)))
  intro v
  simp only [GroundHS,DefinableMinimaChoice.realize_rename,appendValue,mapLast,Function.comp_def]

include alg zfL in
theorem OnTuple.update {m} (t i x u : Fin m) :
    OnTuple hM s seed (fun v => SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) (v t) (v i) (v x) (v u)) := by
  let φ : Project.Formula 1 m := SetTheory.Internal.senv_update_m (𝒞 := PureKuratowskiProject.convention)
    (.bound t) (.bound i) (.bound x) (.bound u)
  have closed : φ.FreeClosed := by apply SetTheory.Internal.senv_update_m_freeClosed <;> rfl
  apply OnTuple.congr hM s seed (OnTuple.source hM s seed zfL alg (ProjectDecode.formula id φ closed))
  intro v
  exact (ForcingCodeSelection.decode_realizes zfL id φ closed v (fun _ => seed)).trans
    (SetTheory.Internal.senv_update_sat_l (KuratowskiZF.interpretation zfL) (ModelTransfer.extensionality zfL) ..)

def GroundWitness (χ : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (label i tab q : (N).Carrier .set) :=
  ∃ r x u : (N).Carrier .set, Below hM s seed ps r q ∧ GroundHS hM s seed ps x ∧
    SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab i x u ∧ Child hM s seed χ label u r

include alg zfL in
private theorem OnTuple.witness {m χ} (ps : Fin 40 → Fin m) (label i tab q : Fin m) (hχ : Coded hM s χ) :
    OnTuple hM s seed (fun v => GroundWitness hM s seed zfL χ (v ∘ ps) (v label) (v i) (v tab) (v q)) := by
  let up (j : Fin m) := j.castSucc.castSucc.castSucc
  let r := (Fin.last m).castSucc.castSucc
  let x := (Fin.last (m+1)).castSucc
  let u := Fin.last (m+2)
  have lower := OnTuple.below hM s seed zfL alg (up ∘ ps) r (up q)
  have names := OnTuple.hs hM s seed zfL alg (up ∘ ps) x
  have next := OnTuple.update hM s seed zfL alg (up tab) (up i) x u
  have child := OnTuple.child hM s seed zfL alg (up label) u r hχ
  have h := OnTuple.and hM s seed alg lower (OnTuple.and hM s seed alg names (OnTuple.and hM s seed alg next child))
  apply OnTuple.congr hM s seed (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg h)))
  intro v
  simp only [GroundWitness,Function.comp_def,up,r,x,u,Fin.lastCases_castSucc,Fin.lastCases_last]

include alg zfL in
private theorem OnTuple.quant {m χ} (ps : Fin 40 → Fin m) (label i tab p : Fin m) (hχ : Coded hM s χ) :
    OnTuple hM s seed (fun v => ∀ q : (N).Carrier .set, Below hM s seed (v ∘ ps) q (v p) →
      GroundWitness hM s seed zfL χ (v ∘ ps) (v label) (v i) (v tab) q) := by
  let q := Fin.last m
  have lower := OnTuple.below hM s seed zfL alg (fun i => (ps i).castSucc) q p.castSucc
  have found := OnTuple.witness hM s seed zfL alg (fun j => (ps j).castSucc) label.castSucc i.castSucc tab.castSucc q hχ
  have missed := OnTuple.and hM s seed alg lower (OnTuple.neg hM s seed alg found)
  apply OnTuple.congr hM s seed (OnTuple.neg hM s seed alg (OnTuple.existsE hM s seed zfL alg missed))
  intro v
  simp only [q,Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last]
  exact ⟨fun no r hr => Classical.byContradiction fun miss => no ⟨r,hr,miss⟩,fun all ⟨r,hr,no⟩ => no (all r hr)⟩

include alg zfL in
theorem quantified {index W E P R H r i j} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (pos : Poset hM (system hM s seed filtered ps) P R) (iw : (V).mem i s.w)
    (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W index)
    (space : (V).IsFunctionSpace (KuratowskiZF.interpretation hM) E s.w s.ground)
    (child : Row hM s seed index E P H j) (clause : ∀ f, (V).mem f E → ∀ p : (N).Carrier .set, (V).mem p.val P →
      (ForcesRow hM H r f p.val ↔ RowClause hM (system hM s seed filtered ps) P R H f p.val i j 3)) : Row hM s seed index E P H r := by
  obtain ⟨a,χ,hχ,atJ⟩ := child
  obtain ⟨k,kl,atSlot⟩ := idx.1.2.2 i iw
  let ix : (N).Carrier .set := ⟨k,kl⟩
  let ps' : Fin 42 → (N).Carrier .set := appendValue a (appendValue ix ps)
  let old := @Internal.HornBinderSyntax.old 2 42
  let col := @Internal.HornBinderSyntax.slot 2 42
  let gps := fun l : Fin 40 => col l.castSucc.castSucc
  have represented := OnTuple.quant hM s seed zfL alg gps (col (Fin.last 41)) (col (Fin.last 40).castSucc) (old 0) (old 1) hχ
  obtain ⟨label,code,ok,read⟩ := specialize hM s seed zfL alg (n := 2) ps' represented
  refine ⟨label,code,ok,?_⟩
  intro f hf tab tracks p hp t packed
  let v : Fin 2 → (N).Carrier .set := tab ::: p ::: Fin.elim0
  have gps_eq : extend v 42 ps' ∘ gps = ps := by
    funext l
    simp only [Function.comp_def,gps,col,extend_slot,ps',appendValue,Fin.lastCases_castSucc]
  have out := read v t packed
  simp only [old,col,extend_old,extend_slot,gps_eq,ps',appendValue,Fin.lastCases_last,Fin.lastCases_castSucc] at out
  apply out.trans (Iff.trans ?_ (clause f hf p hp).symm)
  let I := KuratowskiZF.interpretation hM
  let model := ModelTransfer.project_models_iff.mp hM
  have fn := (space f).mp hf
  have atWitness (q : (N).Carrier .set) (hq : (V).mem q.val P) :
      GroundWitness hM s seed zfL χ ps a ix tab q ↔ ∃ b, (V).mem b P ∧ (V).PairMember I b q.val R ∧
        Witness hM (system hM s seed filtered ps) H f b i j := by
    constructor
    · rintro ⟨b,x,u,lower,hs,new,hit⟩
      obtain ⟨hb,bq⟩ := (below_at hM s seed filtered ps pos b q hq).mp lower
      obtain ⟨f',up,fn'⟩ := SetTheory.Internal.senv_update_exists_l I model fn iw x.property
      have tracked := ConstructibleAssignmentCode.tracks_update hM seed.property zfL idx atSlot tracks up new
      exact ⟨b.val,hb,bq,x.val,x.property,(hs_at hM s seed filtered ps x).mpr hs,f',up,
        (child_at hM s seed zfL (atJ f' ((space f').mpr fn') u tracked b hb)).mp hit⟩
    · rintro ⟨b,hb,bq,x,hx,hs,f',up,hit⟩
      let B : (N).Carrier .set := ⟨b,((pos.1 b).mp hb).1⟩
      let X : (N).Carrier .set := ⟨x,hx⟩
      obtain ⟨u,new⟩ := overwrite zfL tab ix X
      have tracked := ConstructibleAssignmentCode.tracks_update hM seed.property zfL idx atSlot tracks up new
      exact ⟨B,X,u,(below_at hM s seed filtered ps pos B q hq).mpr ⟨hb,bq⟩,(hs_at hM s seed filtered ps X).mp hs,new,
        (child_at hM s seed zfL (atJ f' ((space f').mpr (up.function_l I fn iw hx)) u tracked B hb)).mpr hit⟩
  constructor
  · intro all q hq qp
    let Q : (N).Carrier .set := ⟨q,((pos.1 q).mp hq).1⟩
    exact (atWitness Q hq).mp (all Q ((below_at hM s seed filtered ps pos Q p hp).mpr ⟨hq,qp⟩))
  · intro all q lower
    obtain ⟨hq,qp⟩ := (below_at hM s seed filtered ps pos q p hp).mp lower
    exact (atWitness q hq).mpr (all q.val hq qp)

end PPAC.Migration.CheckerRowTrace
