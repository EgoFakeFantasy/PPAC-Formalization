import PPAC.Migration.CodedMembership
import PPAC.Migration.GenericThrough
import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingConcreteSystem
import PPAC.Migration.ForcingPairUnion
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Satisfaction

namespace PPAC.Migration.SymmetricQuotient
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384

private abbrev pairConvention := PureKuratowskiProject.convention

/-- Read a source formula over the carrier and membership graph of the coded
ground. In particular the filter will be quantified over in the outer model. -/
def readGround {n m} (X R : Fin m) (v : Fin n → Fin m) : Source.Formula n → Project.Formula 1 m
  | .bot => .falsum
  | .mem i j => Project.Formula.orderedPairMem pairConvention (.bound (v i)) (.bound (v j)) (.bound R)
  | .equal i j => Project.Formula.extensionalEq (.bound (v i)) (.bound (v j))
  | .imp φ ψ => .imp (readGround X R v φ) (readGround X R v ψ)
  | .conj φ ψ => .conj (readGround X R v φ) (readGround X R v ψ)
  | .disj φ ψ => .disj (readGround X R v φ) (readGround X R v ψ)
  | .all φ => Project.Formula.forallMem (.bound X) (readGround X.succ R.succ (ProjectSyntax.lift v) φ)
  | .ex φ => Project.Formula.existsMem (.bound X) (readGround X.succ R.succ (ProjectSyntax.lift v) φ)

@[simp] theorem readGround_closed {n m} (X R : Fin m) (v : Fin n → Fin m) (φ : Source.Formula n) :
    (readGround X R v φ).FreeClosed := by
  induction φ generalizing m with
  | bot | equal => simp [readGround, Definitional.Formula.FreeClosed]
  | mem i j => exact Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl
  | imp _ _ ih jh | conj _ _ ih jh | disj _ _ ih jh =>
    simpa only [readGround, Definitional.Formula.FreeClosed] using And.intro (ih X R v) (jh X R v)
  | all _ ih | ex _ ih => simp [readGround, ih]

universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}
local notation "V" => Project.FirstOrderSemantics.reduct M

/-- Quantifiers range over the set carrier. Membership reads the membership
graph of the coded ground even when the carrier is nontransitive. -/
def groundValue {A : Type u} (D : A → Prop) (E : A → A → Prop) {n}
    (v : Fin n → A) : Source.Formula n → Prop
  | .bot => False
  | .mem i j => E (v i) (v j)
  | .equal i j => v i = v j
  | .imp φ ψ => groundValue D E v φ → groundValue D E v ψ
  | .conj φ ψ => groundValue D E v φ ∧ groundValue D E v ψ
  | .disj φ ψ => groundValue D E v φ ∨ groundValue D E v ψ
  | .all φ => ∀ a, D a → groundValue D E (Fin.lastCases a v) φ
  | .ex φ => ∃ a, D a ∧ groundValue D E (Fin.lastCases a v) φ

private theorem readLift {A : Type u} {m n} (env : Fin m → A) (v : Fin n → Fin m) (x : A) :
    (fun i : Fin (n+1) => Fin.cases (motive := fun _ => A) x env (ProjectSyntax.lift v i)) =
      (fun i => Fin.lastCases (motive := fun _ => A) x (fun j => env (v j)) i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [ProjectSyntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]

theorem readGround_correct (hM : FirstOrder.Theory.Models M nativeZF) {n m}
    (env : SetTheory.Env V m) (X R : Fin m) (v : Fin n → Fin m) (φ : Source.Formula n) :
    Project.Formula.satisfies env (readGround X R v φ) ↔
      groundValue (fun a => (V).mem a (env.bound X))
        (fun a b => (V).PairMember (KuratowskiZF.interpretation hM) a b (env.bound R))
        (fun i => env.bound (v i)) φ := by
  induction φ generalizing m with
  | bot | mem | equal =>
    simp only [readGround, groundValue, Project.Formula.satisfies_falsum_iff,
      Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
      Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM), Project.Term.eval_bound]
  | imp p q ih jh | conj p q ih jh | disj p q ih jh =>
    simp only [readGround, groundValue, Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_disj_iff, ih, jh]
  | all p ih | ex p ih =>
    simp only [readGround, groundValue, Project.Formula.satisfies_forallMem_iff, Project.Formula.satisfies_existsMem_iff,
      Project.Term.eval_bound, ih, SetTheory.Env.push, Fin.cases_succ, readLift]

/-- Same forty ground parameters, condition set and forcing order as forces_target. -/
def atomicBody (equality : Bool) : Source.Formula 43 :=
  ForcingAtomicRelations.forces equality
    (ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) 18)
    (Fin.castAdd 3) 33 40 41 42

def hsBody : Source.Formula 41 := ForcingPairUnion.domain ForcingConcreteSystem.forcingRho 34 35

structure GroundData (A : Type u) where
  carrier : A
  relation : A
  filter : A
  params : Fin 40 → A

abbrev Ground (n : Nat) := GroundData (Fin n)

def GroundData.map {A B} (s : GroundData A) (f : A → B) : GroundData B :=
  ⟨f s.carrier, f s.relation, f s.filter, fun i => f (s.params i)⟩

def Ground.up {n} (g : Ground n) : Ground (n+1) :=
  ⟨g.carrier.succ,g.relation.succ,g.filter.succ,fun i => (g.params i).succ⟩

def hs {n} (g : Ground n) (a : Fin n) := readGround g.carrier g.relation (Fin.lastCases a g.params) hsBody

/-- EqG and MemG from ForcingQuotient.AtomicData: one condition in the
outer filter witnesses the original atomic forcing relation in the ground. -/
def atFilter {n} (eq : Bool) (g : Ground n) (a b : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound g.filter) (.conj (.mem .newest (.bound g.carrier.succ))
    (readGround g.carrier.succ g.relation.succ
      (Fin.lastCases 0 (Fin.lastCases b.succ (Fin.lastCases a.succ g.up.params))) (atomicBody eq)))

def classAt {n} (g : Ground n) (a C : Fin n) : Project.Formula 1 n := .forallE
  (.iff (.mem .newest (.bound C.succ)) (.conj (.mem .newest (.bound g.carrier.succ))
    (.conj (hs g.up 0) (atFilter true g.up a.succ 0))))

def represented {n} (g : Ground n) (C : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound g.carrier) (.conj (hs g.up 0) (classAt g.up 0 C.succ))

def quotientMem {n} (g : Ground n) (C D : Fin n) : Project.Formula 1 n :=
  Project.Formula.existsMem (.bound g.carrier) (.conj (hs g.up 0) (.conj (classAt g.up 0 C.succ)
    (Project.Formula.existsMem (.bound g.carrier.succ) (.conj (hs g.up.up 0)
      (.conj (classAt g.up.up 0 D.succ.succ) (atFilter false g.up.up 1 0))))))

attribute [local irreducible] hsBody atomicBody
derive_free_closed hs
derive_free_closed atFilter
derive_free_closed classAt
derive_free_closed represented
derive_free_closed quotientMem

abbrev appendValue {A : Type u} {n} (a : A) (v : Fin n → A) : Fin (n+1) → A := Fin.lastCases (motive := fun _ => A) a v

theorem mapLast {A B : Type _} {n} (f : A → B) (a : A) (v : Fin n → A) :
    (fun i => f (Fin.lastCases (motive := fun _ => A) a v i)) = appendValue (f a) (fun j => f (v j)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [appendValue, Fin.lastCases_castSucc, Fin.lastCases_last]

variable (hM : FirstOrder.Theory.Models M nativeZF)

def inGround {n} (s : GroundData (V).Domain) (values : Fin n → (V).Domain) (φ : Source.Formula n) :=
  groundValue (fun a => (V).mem a s.carrier)
    (fun a b => (V).PairMember (KuratowskiZF.interpretation hM) a b s.relation) values φ

def isHS (s : GroundData (V).Domain) (a : (V).Domain) :=
  inGround hM s (appendValue a s.params) hsBody

def meetsAtom (s : GroundData (V).Domain) (eq : Bool) (a b : (V).Domain) :=
  ∃ p, (V).mem p s.filter ∧ (V).mem p s.carrier ∧
    inGround hM s (appendValue p (appendValue b (appendValue a s.params))) (atomicBody eq)

def isClass (s : GroundData (V).Domain) (a C : (V).Domain) :=
  ∀ y, (V).mem y C ↔ (V).mem y s.carrier ∧ isHS hM s y ∧ meetsAtom hM s true a y

def hasRep (s : GroundData (V).Domain) (C : (V).Domain) :=
  ∃ a, (V).mem a s.carrier ∧ isHS hM s a ∧ isClass hM s a C

def memRep (s : GroundData (V).Domain) (C D : (V).Domain) :=
  ∃ a, (V).mem a s.carrier ∧ isHS hM s a ∧ isClass hM s a C ∧
    ∃ b, (V).mem b s.carrier ∧ isHS hM s b ∧ isClass hM s b D ∧ meetsAtom hM s false a b

theorem atHS {n} (env : SetTheory.Env V n) (g : Ground n) (a : Fin n) :
    Project.Formula.satisfies env (hs g a) ↔ isHS hM (g.map env.bound) (env.bound a) := by
  simp only [hs,isHS,inGround,GroundData.map,readGround_correct hM,mapLast]

theorem atAtom {n} (env : SetTheory.Env V n) (g : Ground n) (e : Bool) (a b : Fin n) :
    Project.Formula.satisfies env (atFilter e g a b) ↔ meetsAtom hM (g.map env.bound) e (env.bound a) (env.bound b) := by
  simp only [atFilter,meetsAtom,inGround,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    readGround_correct hM,mapLast,GroundData.map,Ground.up,SetTheory.Env.push,Fin.cases_succ,Fin.cases_zero]
  rfl

private theorem up_map {n} (env : SetTheory.Env V n) (s : Ground n) (y : (V).Domain) :
    s.up.map (env.push y).bound = s.map env.bound := rfl

theorem atClass {n} (env : SetTheory.Env V n) (g : Ground n) (a C : Fin n) :
    Project.Formula.satisfies env (classAt g a C) ↔ isClass hM (g.map env.bound) (env.bound a) (env.bound C) := by
  simp only [classAt,isClass,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    atHS hM,atAtom hM,GroundData.map,Ground.up,SetTheory.Env.push,
    Fin.cases_succ,Fin.cases_zero]
  rfl

theorem atRep {n} (env : SetTheory.Env V n) (g : Ground n) (C : Fin n) :
    Project.Formula.satisfies env (represented g C) ↔ hasRep hM (g.map env.bound) (env.bound C) := by
  simp only [represented,hasRep,Project.Formula.satisfies_existsMem_iff,Project.Term.eval_bound,
    Project.Formula.satisfies_conj_iff,atHS hM,atClass hM,GroundData.map,SetTheory.Env.push,
    Fin.cases_zero,Fin.cases_succ]
  rfl

private theorem atMembership {n} (env : SetTheory.Env V n) (g : Ground n) (C D : Fin n) :
    Project.Formula.satisfies env (quotientMem g C D) ↔ memRep hM (g.map env.bound) (env.bound C) (env.bound D) := by
  simp only [quotientMem,memRep,Project.Formula.satisfies_existsMem_iff,Project.Term.eval_bound,
    Project.Formula.satisfies_conj_iff,atHS hM,atClass hM,atAtom hM,GroundData.map,Ground.up,
    SetTheory.Env.push,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem makeClass {n} (g : Ground n) (env : SetTheory.Env V n) (a : (V).Domain) :
    ∃ C, isClass hM (g.map env.bound) a C := by
  let test : Project.UnarySchema (n+1) :=
    { body := .conj (hs g.up.up 0) (atFilter true g.up.up 1 0)
      freeClosed := by simp [Definitional.Formula.FreeClosed] }
  have atTest (y : (V).Domain) : test.denote (env.push a) y ↔
      isHS hM (g.map env.bound) y ∧ meetsAtom hM (g.map env.bound) true a y := by
    simp only [test,Project.UnarySchema.denote,Project.Formula.satisfies_conj_iff,atHS hM,atAtom hM,up_map]
    rfl
  obtain ⟨C, hC⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) test
    (env.push a) (env.bound g.carrier)
  exact ⟨C,fun y => (hC y).trans (and_congr Iff.rfl (atTest y))⟩

/-- In the outer ZF universe, form the set of precisely the represented
classes and its membership graph, using the original two atomic formulas. -/
theorem build {n} (g : Ground n) (env : SetTheory.Env V n)
    (inhabited : ∃ a, (V).mem a (env.bound g.carrier) ∧ isHS hM (g.map env.bound) a) :
    ∃ Q R c, SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hM) c Q R ∧
      (∀ C, (V).mem C Q ↔ hasRep hM (g.map env.bound) C) ∧
      ∀ C D, (V).PairMember (KuratowskiZF.interpretation hM) C D R ↔ memRep hM (g.map env.bound) C D := by
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨power, hp⟩ := ZF.exists_powerSet zf (env.bound g.carrier)
  let test : Project.UnarySchema n := ⟨represented g.up 0, represented_freeClosed ..⟩
  obtain ⟨Q, hQ⟩ := ZF.separation_exists_d zf test env power
  have carrier (C : (V).Domain) : (V).mem C Q ↔ hasRep hM (g.map env.bound) C := by
    have correct : test.denote env C ↔ hasRep hM (g.map env.bound) C :=
      atRep hM (env.push C) g.up 0
    constructor
    · exact fun inside => correct.mp ((hQ C).mp inside).2
    · intro rep
      have inTest := correct.mpr rep
      obtain ⟨a,_,_,read⟩ := rep
      exact (hQ C).mpr ⟨(hp C).mpr (fun y hy => ((read y).mp hy).1), inTest⟩
  obtain ⟨a,ha,hsA⟩ := inhabited
  obtain ⟨C,representedA⟩ := makeClass hM g env a
  let edge : Project.BinarySchema n := ⟨quotientMem g.up.up 1 0, quotientMem_freeClosed ..⟩
  obtain ⟨c,R,structureCode,edges⟩ := SetTheory.Internal.smdl_exists_l (KuratowskiZF.interpretation hM)
    zf edge env (X := Q) ⟨C,(carrier C).mpr ⟨a,ha,hsA,representedA⟩⟩
  refine ⟨Q,R,c,structureCode,carrier,?_⟩
  intro C D
  have correct : edge.denote env C D ↔ memRep hM (g.map env.bound) C D :=
    atMembership hM ((env.push C).push D) g.up.up 1 0
  constructor
  · exact fun entry => correct.mp ((edges C D).mp entry).2.2
  · intro entry
    have inEdge := correct.mpr entry
    obtain ⟨a,ha,aHS,ca,b,hb,bHS,cb,_⟩ := entry
    exact (edges C D).mpr ⟨(carrier C).mpr ⟨a,ha,aHS,ca⟩,
      (carrier D).mpr ⟨b,hb,bHS,cb⟩,inEdge⟩

def quotientData {n} (g : Ground n) (Q R c : Fin n) : Project.Formula 1 n :=
  .conj (SetTheory.Internal.smdl_m (𝒞 := pairConvention) (.bound c) (.bound Q) (.bound R))
    (.conj (.forallE (.iff (.mem .newest (.bound Q.succ)) (represented g.up 0)))
      (.forallE (.forallE (.iff (Project.Formula.orderedPairMem pairConvention (.bound 1) .newest (.bound R.succ.succ))
        (quotientMem g.up.up 1 0)))))

derive_free_closed quotientData

def quotientExists {n} (g : Ground n) : Project.Sentence where
  formula := Project.Formula.forallClosure n
    (.imp (Project.Formula.existsMem (.bound g.carrier) (hs g.up 0))
      (.existsE (.existsE (.existsE (quotientData g.up.up.up 2 1 0)))))
  freeClosed := by simp [Definitional.Formula.FreeClosed]

/-- Original-kernel set-existence theorem for the named quotient and its
specific relation. The premise supplies a ground HS name to inhabit it. -/
theorem quotient_kernel_certificate {n} (g : Ground n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (quotientExists g)) := by
  apply ModelTransfer.derives
  intro M hM
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (quotientExists g)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n := ⟨bound,free⟩
  simp only [Project.Formula.satisfies_imp_iff, Project.Formula.satisfies_existsMem_iff,
    Project.Formula.satisfies_exists_iff, Project.Term.eval_bound, atHS hM]
  intro name
  obtain ⟨Q,R,c,model,carrier,edges⟩ := build hM g env name
  refine ⟨Q,R,c,?_⟩
  simp only [quotientData, Project.Formula.satisfies_conj_iff, SetTheory.Internal.smdl_sat_l
    (KuratowskiZF.interpretation hM),Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    Project.Term.eval_bound,atRep hM,atMembership hM]
  exact ⟨model,carrier,edges⟩

theorem valueOnCarrier {A : Type u} (D : A → Prop) (E : A → A → Prop) {n}
    (v : Fin n → {a // D a}) (φ : Source.Formula n) :
    groundValue D E (fun i => (v i).val) φ ↔ Source.Formula.Realize
      (fun a b : {a // D a} => E a.val b.val) v φ := by
  induction φ with
  | bot | mem => simp only [groundValue, Source.Formula.Realize]
  | equal => simp only [groundValue, Source.Formula.Realize, Subtype.ext_iff]
  | imp p q ih jh | conj p q ih jh | disj p q ih jh =>
    simp only [groundValue, Source.Formula.Realize, ih, jh]
  | all p ih =>
    constructor
    · intro h a
      apply (ih (appendValue a v)).mp
      simpa only [appendValue,mapLast] using! h a.val a.property
    · intro h a ha
      let b : {a // D a} := ⟨a,ha⟩
      simpa only [appendValue,mapLast] using! (ih (appendValue b v)).mpr (h b)
  | ex p ih =>
    constructor
    · rintro ⟨a,ha,h⟩
      let b : {a // D a} := ⟨a,ha⟩
      refine ⟨b,(ih (appendValue b v)).mp ?_⟩
      simpa only [appendValue,mapLast] using! h
    · rintro ⟨b,h⟩
      refine ⟨b.val,b.property,?_⟩
      simpa only [appendValue,mapLast] using! (ih (appendValue b v)).mpr h

def codedGround (s : GroundData (V).Domain) (hX : ∃ x, (V).mem x s.carrier) :
    FirstOrder.Structure.{0,0,0,u} ℒ := CodedMembership.onCode hM s.carrier s.relation hX

abbrev systemOrder := ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) (18 : Fin 40)

def groundParameters (s : GroundData (V).Domain) (h : ∀ i, (V).mem (s.params i) s.carrier) :
    Fin 40 → {x // (V).mem x s.carrier} := fun i => ⟨s.params i,h i⟩

private theorem atomicBody_realize {N : FirstOrder.Structure.{0,0,0,u} ℒ}
    (v : Fin 40 → N.Carrier .set) (a b p : N.Carrier .set) (eq : Bool) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (appendValue p (appendValue b (appendValue a v))) (atomicBody eq) ↔
        ForcingAtomicRelations.Forces (M := N) eq systemOrder v (v 33) a b p := by
  unfold atomicBody
  rw [ForcingAtomicRelations.forces_semantics (M := N)]
  have old : (fun i : Fin 40 => appendValue p (appendValue b (appendValue a v)) (Fin.castAdd 3 i)) = v := by
    funext i
    change Fin.lastCases p (appendValue b (appendValue a v)) i.castSucc.castSucc.castSucc = v i
    simp only [Fin.lastCases_castSucc,appendValue]
  rw [old]
  change ForcingAtomicRelations.Forces (M := N) eq systemOrder v
    (appendValue p (appendValue b (appendValue a v)) (33 : Fin 40).castSucc.castSucc.castSucc)
    (appendValue p (appendValue b (appendValue a v)) (Fin.last 40).castSucc.castSucc)
    (appendValue p (appendValue b (appendValue a v)) (Fin.last 41).castSucc)
    (appendValue p (appendValue b (appendValue a v)) (Fin.last 42)) ↔ _
  simp only [appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem atomic_on_name (s : GroundData (V).Domain)
    (h : ∀ i, (V).mem (s.params i) s.carrier) (eq : Bool)
    (a b p : {x // (V).mem x s.carrier}) :
    inGround hM s (appendValue p.val (appendValue b.val (appendValue a.val s.params))) (atomicBody eq) ↔
      ForcingAtomicRelations.Forces (M := codedGround hM s ⟨a.val,a.property⟩) eq systemOrder
        (groundParameters s h) (groundParameters s h 33) a b p := by
  let v := groundParameters s h
  have read := valueOnCarrier (fun x => (V).mem x s.carrier)
    (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y s.relation)
    (appendValue p (appendValue b (appendValue a v))) (atomicBody eq)
  have dep := read.trans (atomicBody_realize (N := codedGround hM s ⟨a.val,a.property⟩) v a b p eq)
  simpa only [inGround,appendValue,mapLast,v,groundParameters] using dep

private theorem filter_atom_correct (s : GroundData (V).Domain)
    (h : ∀ i, (V).mem (s.params i) s.carrier) (eq : Bool)
    (a b : {x // (V).mem x s.carrier}) :
    meetsAtom hM s eq a.val b.val ↔
      ∃ p : {x // (V).mem x s.carrier}, (V).mem p.val s.filter ∧
        ForcingAtomicRelations.Forces (M := codedGround hM s ⟨a.val,a.property⟩) eq systemOrder
          (groundParameters s h) (groundParameters s h 33) a b p := by
  have atCondition := atomic_on_name hM s h eq a b
  constructor
  · rintro ⟨p,inFilter,inX,force⟩
    exact ⟨⟨p,inX⟩,inFilter,(atCondition ⟨p,inX⟩).mp force⟩
  · rintro ⟨p,inFilter,force⟩
    exact ⟨p.val,inFilter,p.property,(atCondition p).mpr force⟩

theorem hs_correct (s : GroundData (V).Domain)
    (h : ∀ i, (V).mem (s.params i) s.carrier) (a : {x // (V).mem x s.carrier}) :
    isHS hM s a.val ↔ ForcingClassEvaluation.Predicate (M := codedGround hM s ⟨a.val,a.property⟩)
      hsBody (groundParameters s h) a := by
  have read := valueOnCarrier (fun x => (V).mem x s.carrier)
    (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y s.relation)
    (appendValue a (groundParameters s h)) hsBody
  simpa only [isHS,inGround,appendValue,mapLast,groundParameters,ForcingClassEvaluation.Predicate,
    codedGround,CodedMembership.onCode,Project.FirstOrderSemantics.reduct] using! read

theorem core_has_name {N : FirstOrder.Structure.{0,0,0,u} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 40 → N.Carrier .set)
    (core : ForcingConcreteSystem.Core hN v) :
    ForcingClassEvaluation.Predicate (M := N) hsBody v (v 1) := by
  obtain ⟨_,_,_,pres,group,filter,_,_,_,_,_,_,_,empty,_⟩ := core
  unfold hsBody
  apply (ForcingPairUnion.domain_semantics v ForcingConcreteSystem.forcingRho 34 35 (v 1)).mpr
  have family := ForcingProductFamily.family hN (fun i => v (ForcingConcreteSystem.forcingRho i)) pres group
  exact ForcingHS.empty_hs hN ForcingProductFamily.actionFormula (fun i => v (ForcingConcreteSystem.forcingRho i))
    (v 34) (v 33) (v 35) (v 1) (fun g hg => by
      obtain ⟨a,ha⟩ := family.1 g hg
      exact ⟨a,ha,(family.2 g a hg ha).1⟩)
    ((filter (v 34)).mpr (ForcingSupportFilter.top_supported hN group (v 13))) empty

/-- The actual core provides the empty HS name used by the native quotient
certificate. All forty ground parameters are the same parameters in the core. -/
theorem quotient_of_core {n} (g : Ground n) (env : SetTheory.Env V n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside)) :
    ∃ Q R c, Project.Formula.satisfies (((env.push Q).push R).push c) (quotientData g.up.up.up 2 1 0) := by
  let s := g.map env.bound
  let v := groundParameters s inside
  have seed := (hs_correct hM s inside (v 1)).mpr (core_has_name hN v core)
  have certificate := (quotient_kernel_certificate g).semantically_entails M hM
  have all := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (quotientExists g)).mp certificate
  have root := (Project.Formula.satisfies_forallClosure_iff env.free _).mp (all env.free) env.bound
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_existsMem_iff,
    Project.Formula.satisfies_exists_iff,Project.Term.eval_bound] at root
  exact root ⟨s.params 1, inside 1, (atHS hM (env.push (s.params 1)) g.up 0).mpr seed⟩

section AtomicTruth
variable {N : FirstOrder.Structure.{0,0,0,u} ℒ}
private abbrev Below (v : Fin 40 → N.Carrier .set) := ForcingMapConditions.MapRel (M := N) systemOrder v

/-- Only the filter laws actually used for atoms. Density is needed for the
later negation and existential clauses of the truth lemma. -/
structure DirectedConditions (v : Fin 40 → N.Carrier .set) (G : N.Carrier .set → Prop) : Prop where
  nonempty : ∃ p, G p
  condition : ∀ p, G p → (Project.FirstOrderSemantics.reduct N).mem p (v 33)
  directed : ∀ p, G p → ∀ q, G q → ∃ r, G r ∧ Below v r p ∧ Below v r q

private theorem atCommonCondition (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 40 → N.Carrier .set)
    {G : N.Carrier .set → Prop} (filter : DirectedConditions v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33))
    {a b c d : N.Carrier .set} {tag : Bool} {F : N.Carrier .set → Prop}
    (eq : ∃ p, G p ∧ ForcingAtomicRelations.Forces true systemOrder v (v 33) a b p)
    (atom : ∃ p, G p ∧ ForcingAtomicRelations.Forces tag systemOrder v (v 33) c d p)
    (combine : ∀ r, ForcingAtomicRelations.Forces true systemOrder v (v 33) a b r →
      ForcingAtomicRelations.Forces tag systemOrder v (v 33) c d r → F r) : ∃ r, G r ∧ F r := by
  obtain ⟨p,hp,eqAt⟩ := eq
  obtain ⟨q,hq,atomAt⟩ := atom
  obtain ⟨r,hr,hrp,hrq⟩ := filter.directed p hp q hq
  refine ⟨r,hr,combine r (ForcingAtomicBasic.eq_mono hN pre (filter.condition r hr) hrp eqAt) ?_⟩
  cases tag
  · exact ForcingAtomicBasic.mem_mono hN pre (filter.condition r hr) hrq atomAt
  · exact ForcingAtomicBasic.eq_mono hN pre (filter.condition r hr) hrq atomAt

theorem core_preorder (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 40 → N.Carrier .set)
    (core : ForcingConcreteSystem.Core hN v) : ForcingAtomicBasic.PreorderOn systemOrder v (v 33) := by
  obtain ⟨_,monoid,_,pres,_⟩ := core
  exact ForcingProductPoset.preorder v (ForcingConcreteSystem.forcingRho 0) 18
    (ForcingConcreteSystem.forcingRho 6) monoid pres.2.2.2.2.1 pres.2.2.2.1 pres.2.2.2.2.2
end AtomicTruth

private theorem atom_laws (s : GroundData (V).Domain) (inside : ∀ i, (V).mem (s.params i) s.carrier)
    (hN : FirstOrder.Theory.Models (codedGround hM s ⟨s.params 1,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters s inside))
    (filter : DirectedConditions (N := codedGround hM s ⟨s.params 1,inside 1⟩)
      (groundParameters s inside) (fun p => (V).mem p.val s.filter)) :
    let X := {x // (V).mem x s.carrier}
    let E := fun a b : X => meetsAtom hM s true a.val b.val
    let B := fun a b : X => meetsAtom hM s false a.val b.val
    Equivalence E ∧ ∀ a a' b b', E a a' → E b b' → B a b → B a' b' := by
  let v := groundParameters s inside
  let pre := core_preorder hN v core
  let read := filter_atom_correct hM s inside
  constructor
  · constructor
    · intro a
      obtain ⟨p,hp⟩ := filter.nonempty
      exact (read true a a).mpr ⟨p,hp,ForcingAtomicBasic.eq_refl hN pre a p (filter.condition p hp)⟩
    · intro a b h
      obtain ⟨p,hp,hab⟩ := (read true a b).mp h
      exact (read true b a).mpr ⟨p,hp,ForcingAtomicBasic.eq_symm hN hab⟩
    · intro a b c hab hbc
      exact (read true a c).mpr (atCommonCondition hN v filter pre ((read true a b).mp hab)
        ((read true b c).mp hbc) (fun _ left right => ForcingAtomicLaws.eq_trans hN pre left right))
  · intro a a' b b' haa hbb hab
    have left := atCommonCondition hN v filter pre ((read true a a').mp haa) ((read false a b).mp hab)
      (fun _ eq mem => (ForcingAtomicLaws.mem_congr_left hN pre eq).mp mem)
    exact (read false a' b').mpr (atCommonCondition hN v filter pre ((read true b b').mp hbb) left
      (fun _ eq mem => (ForcingAtomicLaws.mem_congr_right hN pre eq).mp mem))

/-- Equality of the represented classes is exactly EqG, and membership in
the coded quotient is exactly MemG on each pair of representatives. -/
theorem class_atoms (s : GroundData (V).Domain) (inside : ∀ i, (V).mem (s.params i) s.carrier)
    (hN : FirstOrder.Theory.Models (codedGround hM s ⟨s.params 1,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters s inside))
    (filter : DirectedConditions (N := codedGround hM s ⟨s.params 1,inside 1⟩)
      (groundParameters s inside) (fun p => (V).mem p.val s.filter))
    (a b : {x // (V).mem x s.carrier}) (C D : (V).Domain)
    (ha : isHS hM s a.val) (hb : isHS hM s b.val)
    (ca : isClass hM s a.val C) (cb : isClass hM s b.val D) :
    (C = D ↔ meetsAtom hM s true a.val b.val) ∧ (memRep hM s C D ↔ meetsAtom hM s false a.val b.val) := by
  obtain ⟨eq,transport⟩ := atom_laws hM s inside hN core filter
  constructor
  · constructor
    · rintro rfl
      exact ((ca b.val).mp ((cb b.val).mpr ⟨b.property,hb,eq.refl b⟩)).2.2
    · intro ab
      apply (ModelTransfer.extensionality hM).eq_of_same_members C D
      intro y
      rw [ca y,cb y]
      apply and_congr_right
      intro hy
      let t : {x // (V).mem x s.carrier} := ⟨y,hy⟩
      exact and_congr Iff.rfl ⟨fun ay => eq.trans (eq.symm ab) (show meetsAtom hM s true a.val t.val from ay),
        fun by' => eq.trans ab (show meetsAtom hM s true b.val t.val from by')⟩
  · constructor
    · rintro ⟨x,hx,hxs,cx,y,hy,hys,cy,edge⟩
      let i : {x // (V).mem x s.carrier} := ⟨x,hx⟩
      let j : {x // (V).mem x s.carrier} := ⟨y,hy⟩
      have xa := ((cx a.val).mp ((ca a.val).mpr ⟨a.property,ha,eq.refl a⟩)).2.2
      have yb := ((cy b.val).mp ((cb b.val).mpr ⟨b.property,hb,eq.refl b⟩)).2.2
      exact transport i a j b xa yb edge
    · exact fun edge => ⟨a.val,a.property,ha,ca,b.val,b.property,hb,cb,edge⟩

/-- The two truth equations on names interpreted in the quotient. -/
def atomicTruth {n} (s : Ground n) (R : Fin n) : Project.Formula 1 n :=
  Project.Formula.forallMem (.bound s.carrier) (.imp (hs s.up 0)
    (Project.Formula.forallMem (.bound s.up.carrier) (.imp (hs s.up.up 0)
      (.forallE (.forallE (.imp (classAt s.up.up.up.up 3 1) (.imp (classAt s.up.up.up.up 2 0)
        (.conj (.iff (Project.Formula.extensionalEq (.bound 1) .newest) (atFilter true s.up.up.up.up 3 2))
          (.iff (Project.Formula.orderedPairMem pairConvention (.bound 1) .newest (.bound R.succ.succ.succ.succ))
            (atFilter false s.up.up.up.up 3 2))))))))))
derive_free_closed atomicTruth

/-- Exact source-model specialization. The same set code witnesses the
construction and both equations for all pairs of ground HS representatives. -/
theorem quotient_atomic_truth_of_core {n} (g : Ground n) (env : SetTheory.Env V n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (filter : DirectedConditions (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
      (groundParameters (g.map env.bound) inside) (fun p => (V).mem p.val (env.bound g.filter))) :
    ∃ Q R c, Project.Formula.satisfies (((env.push Q).push R).push c)
      ((quotientData g.up.up.up 2 1 0).conj (atomicTruth g.up.up.up 1)) := by
  obtain ⟨Q,R,c,structureCode⟩ := quotient_of_core hM g env inside hN core
  refine ⟨Q,R,c,(Project.Formula.satisfies_conj_iff ..).mpr ⟨structureCode,?_⟩⟩
  have hence := ((Project.Formula.satisfies_conj_iff ..).mp
    ((Project.Formula.satisfies_conj_iff ..).mp structureCode).2).2
  simp only [Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),atMembership hM] at hence
  simp only [atomicTruth,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),atHS hM,atAtom hM,atClass hM]
  intro a ha haHS b hb hbHS C D ca cb
  have result := class_atoms hM (g.map env.bound) inside hN core filter ⟨a,ha⟩ ⟨b,hb⟩ C D haHS hbHS ca cb
  exact ⟨result.1,(hence C D).trans result.2⟩

/-- The coded quotient's single truth set uses the ambient omega, the
foundation's legal program codes and all assignments into this same carrier. -/
def truthSet {n} (w Q c codes assignments S : Fin n) : Project.Formula 1 n :=
  .conj (SetTheory.Internal.scode_m (𝒞 := pairConvention) (.bound w) (.bound codes))
    (.conj (Project.Formula.isFunctionSpace pairConvention (.bound assignments) (.bound w) (.bound Q))
      (.conj (Project.Formula.isRelation pairConvention (.bound S)) (.forallE (.forallE
        (.iff (Project.Formula.orderedPairMem pairConvention (.bound 1) .newest (.bound S.succ.succ))
          (.conj (.mem (.bound 1) (.bound codes.succ.succ))
            (.conj (.mem .newest (.bound assignments.succ.succ))
              (SetTheory.Internal.satisfies_m (𝒞 := pairConvention) (.bound w.succ.succ)
                (.bound c.succ.succ) (.bound 1) .newest))))))))

theorem truthSet_closed {n} (w Q c codes assignments S : Fin n) : (truthSet w Q c codes assignments S).FreeClosed := by
  simp -implicitDefEqProofs [truthSet, Definitional.Formula.FreeClosed, Project.Formula.isFunctionSpace,
    SetTheory.Internal.satisfies_closed_l, Project.Formula.isRelation]

private theorem attach_truth_set {n} (env : SetTheory.Env V n) (w Q R c : Fin n)
    (omega : (V).IsOmega (env.bound w))
    (structureCode : SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hM)
      (env.bound c) (env.bound Q) (env.bound R)) :
    Project.Formula.satisfies env (.existsE (.existsE (.existsE
      (truthSet w.succ.succ.succ Q.succ.succ.succ c.succ.succ.succ 2 1 0)))) := by
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨codes,assignments,S,coded,funSpace,relation,truth⟩ :=
    SetTheory.Internal.smdl_satisfaction_l (KuratowskiZF.interpretation hM) zf omega structureCode
  simp only [Project.Formula.satisfies_exists_iff]
  refine ⟨codes,assignments,S,?_⟩
  simp only [truthSet,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,
    SetTheory.Internal.scode_sat_l (KuratowskiZF.interpretation hM) zf.1,
    Project.Formula.satisfies_isFunctionSpace_iff (KuratowskiZF.interpretation hM) zf.1,
    Project.Formula.satisfies_isRelation_iff (KuratowskiZF.interpretation hM),
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    SetTheory.Internal.satisfies_sat_l (KuratowskiZF.interpretation hM) zf.1]
  exact ⟨coded,funSpace,relation,truth⟩

def quotientWithTruth {n} (g : Ground n) (w : Fin n) : Project.Sentence where
  formula := Project.Formula.forallClosure n (.imp (Project.Formula.isOmega (.bound w))
    (.imp (Project.Formula.existsMem (.bound g.carrier) (hs g.up 0))
      (.existsE (.existsE (.existsE (.conj (quotientData g.up.up.up 2 1 0)
        (.existsE (.existsE (.existsE (truthSet w.succ.succ.succ.succ.succ.succ 5 3 2 1 0))))))))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Project.Formula.isOmega,truthSet_closed]

theorem quotient_truth_set_kernel_certificate {n} (g : Ground n) (w : Fin n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (quotientWithTruth g w)) := by
  apply ModelTransfer.derives
  intro M hM
  have fromQuotient := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM)
    (quotientExists g)).mp ((quotient_kernel_certificate g).semantically_entails M hM)
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (quotientWithTruth g w)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n := ⟨bound,free⟩
  have read := (Project.Formula.satisfies_forallClosure_iff free _).mp (fromQuotient free) bound
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff] at read
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,Project.Term.eval_bound,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff]
  intro omega seed
  obtain ⟨Q,R,c,data⟩ := read seed
  refine ⟨Q,R,c,data,?_⟩
  have model := ((SetTheory.Internal.smdl_sat_l (KuratowskiZF.interpretation hM) ..).mp
    ((Project.Formula.satisfies_conj_iff ..).mp data).1)
  have truth := attach_truth_set hM (((env.push Q).push R).push c) w.succ.succ.succ 2 1 0 omega model
  simpa only [Project.Formula.satisfies_exists_iff] using! truth

/-- Interpret the *same* order as the one used by the forcing compiler.
The poset is the coded ground's members of slot 33. -/
def conditionAt {n} (g : Ground n) (p : Fin n) : Project.Formula 1 n :=
  .conj (.mem (.bound p) (.bound g.carrier)) (Project.Formula.orderedPairMem pairConvention
    (.bound p) (.bound (g.params 33)) (.bound g.relation))

def belowAt {n} (g : Ground n) (p q : Fin n) : Project.Formula 1 n :=
  readGround g.carrier g.relation (Fin.lastCases q (Fin.lastCases p g.params)) systemOrder
derive_free_closed conditionAt
derive_free_closed belowAt

def condition (s : GroundData (V).Domain) (p : (V).Domain) :=
  (V).mem p s.carrier ∧ (V).PairMember (KuratowskiZF.interpretation hM) p (s.params 33) s.relation

def below (s : GroundData (V).Domain) (p q : (V).Domain) :=
  inGround hM s (appendValue q (appendValue p s.params)) systemOrder

private theorem atCondition {n} (env : SetTheory.Env V n) (g : Ground n) (p : Fin n) :
    Project.Formula.satisfies env (conditionAt g p) ↔ condition hM (g.map env.bound) (env.bound p) := by
  simp only [conditionAt,condition,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),Project.Term.eval_bound,GroundData.map]

private theorem atBelow {n} (env : SetTheory.Env V n) (g : Ground n) (p q : Fin n) :
    Project.Formula.satisfies env (belowAt g p q) ↔ below hM (g.map env.bound) (env.bound p) (env.bound q) := by
  simp only [belowAt,below,inGround,readGround_correct hM,mapLast,GroundData.map]

theorem below_correct (s : GroundData (V).Domain) (h : ∀ i, (V).mem (s.params i) s.carrier)
    (p q : {x // (V).mem x s.carrier}) : below hM s p.val q.val ↔ ForcingMapConditions.MapRel
      (M := codedGround hM s ⟨p.val,p.property⟩) systemOrder (groundParameters s h) p q := by
  have read := valueOnCarrier (fun x => (V).mem x s.carrier)
    (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y s.relation)
    (appendValue q (appendValue p (groundParameters s h))) systemOrder
  simpa only [below,inGround,appendValue,mapLast,groundParameters,ForcingMapConditions.MapRel,
    codedGround,Project.FirstOrderSemantics.reduct] using! read

def posetData {n} (g : Ground n) (P R : Fin n) : Project.Formula 1 n :=
  .conj (.forallE (.iff (.mem .newest (.bound P.succ)) (conditionAt g.up 0)))
    (.forallE (.forallE (.iff (Project.Formula.orderedPairMem pairConvention (.bound 1) .newest (.bound R.succ.succ))
      (.conj (.mem (.bound 1) (.bound P.succ.succ)) (.conj (.mem .newest (.bound P.succ.succ))
        (belowAt g.up.up 1 0))))))
derive_free_closed posetData

def Poset (s : GroundData (V).Domain) (P R : (V).Domain) :=
  (∀ p, (V).mem p P ↔ condition hM s p) ∧ ∀ p q, (V).PairMember (KuratowskiZF.interpretation hM) p q R ↔
    (V).mem p P ∧ (V).mem q P ∧ below hM s p q

private theorem atPoset {n} (env : SetTheory.Env V n) (g : Ground n) (P R : Fin n) :
    Project.Formula.satisfies env (posetData g P R) ↔ Poset hM (g.map env.bound) (env.bound P) (env.bound R) := by
  simp only [posetData,Poset,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,atCondition hM,atBelow hM,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM)]
  rfl

theorem makePoset {n} (env : SetTheory.Env V n) (g : Ground n) :
    ∃ P R, Poset hM (g.map env.bound) P R := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let s := g.map env.bound
  let test : Project.UnarySchema n := ⟨conditionAt g.up 0,conditionAt_freeClosed ..⟩
  obtain ⟨P,hP⟩ := ZF.separation_exists_d zf test env s.carrier
  have cond p : (V).mem p P ↔ condition hM s p := by
    have c : test.denote env p ↔ condition hM s p := atCondition hM (env.push p) g.up 0
    exact ⟨fun h => c.mp ((hP p).mp h).2,fun h => (hP p).mpr ⟨h.1,c.mpr h⟩⟩
  let edge : Project.BinarySchema n := ⟨belowAt g.up.up 1 0,belowAt_freeClosed ..⟩
  obtain ⟨R,_,edges⟩ := ZF.exists_setRelationOn_of_denote zf (KuratowskiZF.interpretation hM) edge env P
  exact ⟨P,R,cond,fun p q => (edges p q).trans (and_congr Iff.rfl (and_congr Iff.rfl
    (atBelow hM ((env.push p).push q) g.up.up 1 0)))⟩

def actualPreorder {n} (g : Ground n) : Project.Formula 1 n :=
  .conj (.forallE (.imp (conditionAt g.up 0) (belowAt g.up 0 0)))
    (.forallE (.forallE (.forallE (.imp (conditionAt g.up.up.up 2) (.imp (conditionAt g.up.up.up 1)
      (.imp (conditionAt g.up.up.up 0) (.imp (belowAt g.up.up.up 2 1) (.imp (belowAt g.up.up.up 1 0)
        (belowAt g.up.up.up 2 0)))))))))
derive_free_closed actualPreorder

private def ActualPre (s : GroundData (V).Domain) := (∀ p, condition hM s p → below hM s p p) ∧
  ∀ p q r, condition hM s p → condition hM s q → condition hM s r →
    below hM s p q → below hM s q r → below hM s p r

private theorem atPre {n} (env : SetTheory.Env V n) (g : Ground n) :
    Project.Formula.satisfies env (actualPreorder g) ↔ ActualPre hM (g.map env.bound) := by
  simp only [actualPreorder,ActualPre,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,atCondition hM,atBelow hM]
  rfl

private theorem makeGeneric {n} (env : SetTheory.Env V n) (g : Ground n) (w J : (V).Domain)
    (hw : (V).IsOmega w) (countable : (V).IsSetInjectionFromTo (KuratowskiZF.interpretation hM) J (env.bound g.carrier) w)
    (pre : ActualPre hM (g.map env.bound)) (base : condition hM (g.map env.bound) (env.bound (g.params 1))) :
    ∃ P R G, Poset hM (g.map env.bound) P R ∧ GenericThrough.GroundFilter (KuratowskiZF.interpretation hM)
      (env.bound g.carrier) P R (env.bound g.relation) (env.bound (g.params 1)) G := by
  obtain ⟨P,R,pres⟩ := makePoset hM env g
  have order : GenericThrough.IsPre (KuratowskiZF.interpretation hM) P R :=
    ⟨fun p hp => (pres.2 p p).mpr ⟨hp,hp,pre.1 p ((pres.1 p).mp hp)⟩,
      fun p q r hp hq hr pq qr => (pres.2 p r).mpr ⟨hp,hr,pre.2 p q r ((pres.1 p).mp hp)
        ((pres.1 q).mp hq) ((pres.1 r).mp hr) (((pres.2 p q).mp pq).2.2) (((pres.2 q r).mp qr).2.2)⟩⟩
  obtain ⟨G,hG⟩ := GenericThrough.for_coded_ground (KuratowskiZF.interpretation hM)
    (ModelTransfer.project_models_iff.mp hM) hw countable (fun p hp => ((pres.1 p).mp hp).1) order ((pres.1 _).mpr base)
      (E := env.bound g.relation)
  exact ⟨P,R,G,pres,hG⟩

def Ground.useFilter {n} (g : Ground n) (filter : Fin n) : Ground n := {g with filter := filter}

def modelAndTruth {n} (g : Ground n) (w : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.conj (quotientData g.up.up.up 2 1 0)
    (.existsE (.existsE (.existsE (truthSet w.succ.succ.succ.succ.succ.succ 5 3 2 1 0)))))))

private theorem modelAndTruth_closed {n} (g : Ground n) (w : Fin n) : (modelAndTruth g w).FreeClosed := by
  simp -implicitDefEqProofs [modelAndTruth,Definitional.Formula.FreeClosed,truthSet_closed]

def genericModel {n} (g : Ground n) (w : Fin n) : Project.Formula 1 n :=
  let s := g.up.up.up
  .existsE (.existsE (.existsE (.conj (posetData s 2 1)
    (.conj (GenericThrough.genericFilter pairConvention s.carrier s.relation 2 1 (s.params 1) 0)
      (modelAndTruth (s.useFilter 0) w.succ.succ.succ)))))

def genericModelSentence {n} (g : Ground n) (w J : Fin n) : Project.Sentence where
  formula := Project.Formula.forallClosure n (.imp (Project.Formula.isOmega (.bound w))
    (.imp (Project.Formula.isInjectionFromTo pairConvention (.bound J) (.bound g.carrier) (.bound w))
      (.imp (actualPreorder g) (.imp (conditionAt g (g.params 1))
        (.imp (hs g (g.params 1)) (genericModel g w))))))
  freeClosed := by simp -implicitDefEqProofs [genericModel,Definitional.Formula.FreeClosed,
    Project.Formula.isOmega,Project.Formula.isInjectionFromTo,modelAndTruth_closed]

/-- One existential filter through the original top meets all ground-coded
dense sets. That very filter forms the quotient carrying the truth set. -/
theorem generic_model_kernel_certificate {n} (g : Ground n) (w J : Fin n) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (genericModelSentence g w J)) := by
  apply ModelTransfer.derives
  intro M hM
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (genericModelSentence g w J)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n := ⟨bound,free⟩
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,
    Project.Formula.satisfies_isInjectionFromTo_iff I zf.1,Project.Term.eval_bound,atPre hM,atCondition hM,atHS hM]
  intro omega countable pre base name
  obtain ⟨P,R,G,poset,meets⟩ := makeGeneric hM env g (bound w) (bound J) omega countable pre base
  let s := g.up.up.up.useFilter 0
  let atG := ((env.push P).push R).push G
  have cert := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM)
    (quotientWithTruth s w.succ.succ.succ)).mp
      ((quotient_truth_set_kernel_certificate s w.succ.succ.succ).semantically_entails M hM)
  have build := (Project.Formula.satisfies_forallClosure_iff free _).mp (cert free) atG.bound
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,Project.Term.eval_bound,
    Project.Formula.satisfies_existsMem_iff,atHS hM] at build
  have result : Project.Formula.satisfies atG (modelAndTruth s w.succ.succ.succ) :=
    build omega ⟨bound (g.params 1),base.1,name⟩
  simp only [genericModel,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GenericThrough.genericFilter_sat I,atPoset hM]
  exact ⟨P,R,G,poset,meets,result⟩

theorem core_top {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (v : Fin 40 → N.Carrier .set) (core : ForcingConcreteSystem.Core hN v) :
    (Project.FirstOrderSemantics.reduct N).mem (v 1) (v 33) := by
  obtain ⟨_,_,_,pres,_,_,_,_,_,_,_,_,_,empty,_⟩ := core
  exact (pres.2.2.2.2.2 (v 1)).mpr (Or.inl empty)

theorem pre_of_core (s : GroundData (V).Domain) (inside : ∀ i, (V).mem (s.params i) s.carrier)
    (hN : FirstOrder.Theory.Models (codedGround hM s ⟨s.params 1,inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters s inside)) : ActualPre hM s := by
  have pre := core_preorder hN _ core
  constructor
  · intro p hp
    let x : {x // (V).mem x s.carrier} := ⟨p,hp.1⟩
    exact (below_correct hM s inside x x).mpr (pre.1 x hp.2)
  · intro p q r hp hq hr pq qr
    let x : {x // (V).mem x s.carrier} := ⟨p,hp.1⟩
    let y : {x // (V).mem x s.carrier} := ⟨q,hq.1⟩
    let z : {x // (V).mem x s.carrier} := ⟨r,hr.1⟩
    exact (below_correct hM s inside x z).mpr (pre.2 x y z hp.2 hq.2 hr.2
      ((below_correct hM s inside x y).mp pq) ((below_correct hM s inside y z).mp qr))

/-- Supply the native constructor with the actual core's preorder, top
condition and empty HS name in the same internally countable ground. -/
theorem generic_model_of_core {n} (env : SetTheory.Env V n) (g : Ground n) (w J : Fin n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (omega : (V).IsOmega (env.bound w))
    (index : (V).IsSetInjectionFromTo (KuratowskiZF.interpretation hM) (env.bound J) (env.bound g.carrier) (env.bound w)) :
    Project.Formula.satisfies env (genericModel g w) := by
  let s := g.map env.bound
  let v := groundParameters s inside
  have pre := pre_of_core hM s inside hN core
  have base : condition hM s (env.bound (g.params 1)) := ⟨inside 1,core_top hN v core⟩
  have name := (hs_correct hM s inside (v 1)).mpr (core_has_name hN v core)
  have cert := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (genericModelSentence g w J)).mp
    ((generic_model_kernel_certificate g w J).semantically_entails M hM)
  have build := (Project.Formula.satisfies_forallClosure_iff env.free _).mp (cert env.free) env.bound
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isOmega_iff,
    Project.Formula.satisfies_isInjectionFromTo_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    atPre hM,atCondition hM,atHS hM] at build
  exact build omega index pre base name

/-- Genericity for all dense sets belonging to the decoded ground. -/
structure ModelGeneric {N : FirstOrder.Structure.{0,0,0,u} ℒ}
    (v : Fin 40 → N.Carrier .set) (G : N.Carrier .set → Prop) : Prop extends DirectedConditions v G where
  upward : ∀ p, G p → ∀ q, (Project.FirstOrderSemantics.reduct N).mem q (v 33) → Below v p q → G q
  meets : ∀ A : N.Carrier .set, (∀ p, (Project.FirstOrderSemantics.reduct N).mem p (v 33) →
    ∃ q, (Project.FirstOrderSemantics.reduct N).mem q (v 33) ∧ Below v q p ∧
      (Project.FirstOrderSemantics.reduct N).mem q A) →
    ∃ p, G p ∧ (Project.FirstOrderSemantics.reduct N).mem p A

/-- Separation in the ground turns a definable dense request (with arbitrary
ground parameters) into an actual set reached by this very filter. -/
theorem ModelGeneric.meets_defined {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → N.Carrier .set} {G : N.Carrier .set → Prop} (generic : ModelGeneric v G)
    {k} (φ : Project.UnarySchema k) (ρ : SetTheory.Env (Project.FirstOrderSemantics.reduct N) k)
    (dense : ∀ p, (Project.FirstOrderSemantics.reduct N).mem p (v 33) → ∃ q,
      (Project.FirstOrderSemantics.reduct N).mem q (v 33) ∧ Below v q p ∧ φ.denote ρ q) :
    ∃ p, G p ∧ φ.denote ρ p := by
  obtain ⟨A,read⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hN) φ ρ (v 33)
  obtain ⟨p,hp,hit⟩ := generic.meets A (by
    intro p hp
    obtain ⟨q,hq,pq,yes⟩ := dense p hp
    exact ⟨q,hq,pq,(read q).mpr ⟨hq,yes⟩⟩)
  exact ⟨p,hp,((read p).mp hit).2⟩

theorem ground_filter_correct (s : GroundData (V).Domain)
    (inside : ∀ i, (V).mem (s.params i) s.carrier) {P R G : (V).Domain}
    (poset : Poset hM s P R) (made : GenericThrough.GroundFilter (KuratowskiZF.interpretation hM)
      s.carrier P R s.relation (s.params 1) G) : ModelGeneric (N := codedGround hM s ⟨s.params 1,inside 1⟩)
        (groundParameters s inside) (fun p => (V).mem p.val G) := by
  obtain ⟨base,sub,up,lower,meets⟩ := made
  refine {nonempty := ⟨⟨s.params 1,inside 1⟩,base⟩,condition := ?_,directed := ?_,upward := ?_,meets := ?_}
  · intro p hp
    exact ((poset.1 p.val).mp (sub p.val hp)).2
  · intro p hp q hq
    obtain ⟨r,hr,rp,rq⟩ := lower p.val hp q.val hq
    let t : {a // (V).mem a s.carrier} := ⟨r,((poset.1 r).mp (sub r hr)).1⟩
    exact ⟨t,hr,(below_correct hM s inside t p).mp (((poset.2 r p.val).mp rp).2.2),
      (below_correct hM s inside t q).mp (((poset.2 r q.val).mp rq).2.2)⟩
  · intro p hp q hq pq
    have qP := (poset.1 q.val).mpr ⟨q.property,hq⟩
    exact up p.val hp q.val qP ((poset.2 p.val q.val).mpr ⟨sub _ hp,qP,(below_correct hM s inside p q).mpr pq⟩)
  · intro A dense
    obtain ⟨r,hr,hit⟩ := meets A.val A.property (by
      intro p hp
      have h := (poset.1 p).mp hp
      let t : {a // (V).mem a s.carrier} := ⟨p,h.1⟩
      obtain ⟨q,hq,qp,mem⟩ := dense t h.2
      have qP := (poset.1 q.val).mpr ⟨q.property,hq⟩
      exact ⟨q.val,qP,(poset.2 q.val p).mpr ⟨qP,hp,(below_correct hM s inside q t).mpr qp⟩,mem⟩)
    exact ⟨⟨r,((poset.1 r).mp (sub r hr)).1⟩,hr,hit⟩

/-- Construct the filter, rather than taking one as an argument. The actual
quotient returned here has both atomic equations and its own satisfaction set. -/
theorem generic_atomic_model_of_core {n} (env : SetTheory.Env V n) (g : Ground n) (w J : Fin n)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (omega : (V).IsOmega (env.bound w))
    (index : (V).IsSetInjectionFromTo (KuratowskiZF.interpretation hM) (env.bound J) (env.bound g.carrier) (env.bound w)) :
    ∃ G, ModelGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
        (groundParameters (g.map env.bound) inside) (fun p => (V).mem p.val G) ∧
      let f := g.up.useFilter 0
      ∃ Q R c, Project.Formula.satisfies ((((env.push G).push Q).push R).push c)
        ((quotientData f.up.up.up 2 1 0).conj ((atomicTruth f.up.up.up 1).conj
          (.existsE (.existsE (.existsE (truthSet w.succ.succ.succ.succ.succ.succ.succ 5 3 2 1 0)))))) := by
  let s := g.map env.bound
  let v := groundParameters s inside
  have base : condition hM s (env.bound (g.params 1)) := ⟨inside 1,core_top hN v core⟩
  obtain ⟨P,R,G,poset,ground⟩ := makeGeneric hM env g _ _ omega index (pre_of_core hM s inside hN core) base
  have generic := ground_filter_correct hM s inside poset ground
  refine ⟨G,generic,?_⟩
  let f := g.up.useFilter 0
  obtain ⟨Q,B,c,cert⟩ := quotient_atomic_truth_of_core hM f (env.push G) inside hN core generic.toDirectedConditions
  obtain ⟨model,atoms⟩ := (Project.Formula.satisfies_conj_iff ..).mp cert
  have code := (SetTheory.Internal.smdl_sat_l (KuratowskiZF.interpretation hM) ..).mp
    ((Project.Formula.satisfies_conj_iff ..).mp model).1
  have truth := attach_truth_set hM ((((env.push G).push Q).push B).push c) w.succ.succ.succ.succ 2 1 0 omega code
  exact ⟨Q,B,c,(Project.Formula.satisfies_conj_iff ..).mpr ⟨model,(Project.Formula.satisfies_conj_iff ..).mpr ⟨atoms,truth⟩⟩⟩


section GenericTruth
set_option quotPrecheck false
variable {N : FirstOrder.Structure.{0,0,0,u} ℒ}
local notation "E" => (Project.FirstOrderSemantics.reduct N).mem
local notation "D" => N.Carrier .set

private def deciding : Source.Formula 42 :=
  (Source.Formula.mem (Fin.last 41) (Fin.last 40).castSucc).disj
    (.all ((Source.Formula.mem (Fin.last 42) (33 : Fin 40).castSucc.castSucc.castSucc).imp
      ((ReplacementPredicates.rel systemOrder (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last 42) (Fin.last 41).castSucc).imp
        (Source.Formula.mem (Fin.last 42) (Fin.last 40).castSucc.castSucc).neg)))

private theorem deciding_correct (v : Fin 40 → D) (A p : D) :
    Source.Formula.Realize E (appendValue p (appendValue A v)) deciding ↔
      E p A ∨ ∀ q, E q (v 33) → Below v q p → ¬E q A := by
  simp only [deciding,Source.Formula.Realize,Source.Formula.neg,ForcingMapConditions.rel_semantics (M := N),
    appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]

private theorem source_subset (hN : FirstOrder.Theory.Models N nativeZF) {k}
    (φ : Source.Formula (k+1)) (v : Fin k → D) (P : D) :
    ∃ A, ∀ p, E p A ↔ E p P ∧ ForcingClassEvaluation.Predicate (M := N) φ v p :=
  (GodelDefOutput.separation_semantics E φ).mp
    ((Translation.realizes_sentence N _).mp ((SeparationSyntax.source_separation φ).semantically_entails N hN)) v P

/-- Decide membership in any one ground set. The set parameter may encode
a forcing query about a nonstandard formula of the ground. -/
theorem ModelGeneric.decides_set (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → D} {G : D → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33)) (A : D) :
    ∃ p, G p ∧ (E p A ∨ ∀ q, E q (v 33) → Below v q p → ¬E q A) := by
  obtain ⟨B,read⟩ := source_subset hN deciding (appendValue A v) (v 33)
  have spec (p : D) := (read p).trans (and_congr Iff.rfl (deciding_correct v A p))
  obtain ⟨p,hp,hit⟩ := gen.meets B (by
    intro p hp
    by_cases yes : ∃ q, E q (v 33) ∧ Below v q p ∧ E q A
    · obtain ⟨q,hq,qp,hA⟩ := yes
      exact ⟨q,hq,qp,(spec q).mpr ⟨hq,Or.inl hA⟩⟩
    · exact ⟨p,hp,pre.1 p hp,(spec p).mpr ⟨hp,Or.inr (fun q hq qp hA => yes ⟨q,hq,qp,hA⟩)⟩⟩)
  exact ⟨p,hp,((spec p).mp hit).2⟩

private def OnGeneric (G F : D → Prop) := ∃ p, G p ∧ F p
private def NoExtension (v : Fin 40 → D) (F : D → Prop) (p : D) :=
  ∀ q, E q (v 33) → Below v q p → ¬F q
private def DenseBelow (v : Fin 40 → D) (F : D → Prop) (p : D) :=
  ∀ q, E q (v 33) → Below v q p → ∃ r, E r (v 33) ∧ Below v r q ∧ F r

/-- The negation and local existential steps of the source truth lemma,
uniformly for every ground set of conditions (including coded fibers). -/
theorem ModelGeneric.truth_steps (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → D} {G : D → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33))
    {F : D → Prop} (A : D) (read : ∀ p, E p A ↔ E p (v 33) ∧ F p)
    (mono : ∀ p q, E p (v 33) → E q (v 33) → Below v q p → F p → F q) :
    (OnGeneric G (NoExtension v F) ↔ ¬ OnGeneric G F) ∧
    (OnGeneric G (DenseBelow v F) ↔ OnGeneric G F) := by
  have decide : OnGeneric G F ∨ OnGeneric G (NoExtension v F) := by
    obtain ⟨p,hp,yes|no⟩ := gen.decides_set hN pre A
    · exact Or.inl ⟨p,hp,((read p).mp yes).2⟩
    · exact Or.inr ⟨p,hp,fun q hq qp good => no q hq qp ((read q).mpr ⟨hq,good⟩)⟩
  constructor
  · constructor
    · rintro ⟨p,hp,no⟩ ⟨q,hq,good⟩
      obtain ⟨r,hr,rp,rq⟩ := gen.directed p hp q hq
      exact no r (gen.condition r hr) rp (mono q r (gen.condition q hq) (gen.condition r hr) rq good)
    · intro h
      exact decide.resolve_left h
  · constructor
    · rintro ⟨p,hp,dense⟩
      rcases decide with yes | ⟨q,hq,no⟩
      · exact yes
      · obtain ⟨r,hr,rp,rq⟩ := gen.directed p hp q hq
        have rP := gen.condition r hr
        obtain ⟨s,hs,sr,good⟩ := dense r rP rp
        exact False.elim (no s hs (pre.2 s r q hs rP (gen.condition q hq) sr rq) good)
    · rintro ⟨p,hp,good⟩
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,pre.1 q hq,mono p q (gen.condition p hp) hq qp good⟩⟩


private def equalityEntry {m : Nat} (roles : Fin 40 → Fin m) (x y p : Fin m) : Source.Formula m :=
  let lift (i : Fin m) := i.castSucc.castSucc
  let child := (Fin.last m).castSucc
  let old := Fin.last (m+1)
  .ex (.ex <| (Source.Formula.mem old (lift (roles 33))).conj <|
    (Source.SetLanguage.edge (lift y) child old).conj <|
    (ReplacementPredicates.rel systemOrder (lift ∘ roles) (lift p) old).conj
      (ForcingAtomicRelations.forces true systemOrder (lift ∘ roles) (lift (roles 33)) (lift x) child (lift p)))

private theorem equalityEntry_at {m : Nat} (a : Fin m → D) (roles : Fin 40 → Fin m) (x y p : Fin m) :
    Source.Formula.Realize E a (equalityEntry roles x y p) ↔
      ∃ child old, E old (a (roles 33)) ∧ PureKuratowski.PairMember N child old (a y) ∧
        ForcingMapConditions.MapRel systemOrder (a ∘ roles) (a p) old ∧
        ForcingAtomicRelations.Forces true systemOrder (a ∘ roles) (a (roles 33)) (a x) child (a p) := by
  simp only [equalityEntry,Source.Formula.Realize,KuratowskiZF.source_edge,ForcingMapConditions.rel_semantics (M := N),
    ForcingAtomicRelations.forces_semantics (M := N),Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

/-- On the actual generic, membership selects an entry of the name whose
own condition belongs to the filter, with equality on that same filter. -/
theorem ModelGeneric.membership_entries (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → D} {G : D → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33)) (x y : D) :
    (∃ p, G p ∧ ForcingAtomicRelations.Forces false systemOrder v (v 33) x y p) ↔
      ∃ child old, PureKuratowski.PairMember N child old y ∧ G old ∧
        ∃ p, G p ∧ ForcingAtomicRelations.Forces true systemOrder v (v 33) x child p := by
  let good (p : D) := ∃ child old, E old (v 33) ∧ PureKuratowski.PairMember N child old y ∧
    ForcingMapConditions.MapRel systemOrder v p old ∧ ForcingAtomicRelations.Forces true systemOrder v (v 33) x child p
  let roles (i : Fin 40) := i.castSucc.castSucc.castSucc
  let a := appendValue y (appendValue x v)
  let body := equalityEntry roles (Fin.last 40).castSucc.castSucc (Fin.last 41).castSucc (Fin.last 42)
  obtain ⟨A,subset⟩ := source_subset hN body a (v 33)
  have reads (p : D) : E p A ↔ E p (v 33) ∧ good p := by
    apply (subset p).trans
    apply and_congr Iff.rfl
    change Source.Formula.Realize E (appendValue p a) body ↔ good p
    simpa only [a,roles,good,appendValue,Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last] using
      (equalityEntry_at (N := N) (appendValue p a) roles (Fin.last 40).castSucc.castSucc (Fin.last 41).castSucc (Fin.last 42))
  have mono (p q : D) (hp : E p (v 33)) (hq : E q (v 33)) (qp : Below v q p) (hit : good p) : good q := by
    obtain ⟨child,old,ho,edge,po,eq⟩ := hit
    exact ⟨child,old,ho,edge,pre.2 q p old hq hp ho qp po,ForcingAtomicBasic.eq_mono hN pre hq qp eq⟩
  constructor
  · rintro ⟨p,hp,mem⟩
    have law := ((ForcingAtomicRelations.mem_iff hN systemOrder v (v 33) x y p).mp mem).2
    have dense : DenseBelow v good p := by
      intro q hq qp
      obtain ⟨s,nu,r,hs,sq,hr,edge,sr,eq⟩ := law q hq qp
      exact ⟨s,hs,sq,nu,r,hr,edge,sr,eq⟩
    obtain ⟨s,hs,child,old,ho,edge,so,eq⟩ := (gen.truth_steps hN pre A reads mono).2.mp ⟨p,hp,dense⟩
    exact ⟨child,old,edge,gen.upward s hs old ho so,s,hs,eq⟩
  · rintro ⟨child,old,edge,ho,p,hp,eq⟩
    obtain ⟨s,hs,so,sp⟩ := gen.directed old ho p hp
    exact ⟨s,hs,ForcingAtomicBasic.mem_of_edge_eq hN pre (gen.condition old ho) so edge
      (ForcingAtomicBasic.eq_mono hN pre (gen.condition s hs) sp eq)⟩

/-- The actual entries of a ground set on the encoded generic realize the
membership atom used by the symmetric quotient. -/
theorem name_entries {g : GroundData (V).Domain} {P R} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) (pos : Poset hM g P R)
    (filter : GenericThrough.GroundFilter (KuratowskiZF.interpretation hM) g.carrier P R g.relation (g.params 1) g.filter)
    (x y : {a // (V).mem a g.carrier}) :
    meetsAtom hM g false x.val y.val ↔ ∃ child old : {a // (V).mem a g.carrier},
      PureKuratowski.PairMember (codedGround hM g ⟨g.params 1,ok 1⟩) child old y ∧
      (V).mem old.val g.filter ∧ meetsAtom hM g true x.val child.val := by
  let gen := ground_filter_correct hM g ok pos filter
  have selected := gen.membership_entries zf (core_preorder zf _ core) x y
  exact (filter_atom_correct hM g ok false x y).trans (selected.trans <|
    exists_congr (fun child => exists_congr (fun _ => and_congr Iff.rfl
      (and_congr Iff.rfl (filter_atom_correct hM g ok true x child).symm))))

private abbrev HName (v : Fin 40 → D) := ForcingClassEvaluation.Predicate (M := N) hsBody v
private abbrev ForcingAt {n} (v : Fin 40 → D) (a : Fin n → D) (φ : ForcingFormula.Basic n) (p : D) :=
  ForcingFormula.BasicForce (M := N) systemOrder hsBody v a (v 33) p φ

private theorem force_set (hN : FirstOrder.Theory.Models N nativeZF) {n} (v : Fin 40 → D)
    (a : Fin n → D) (φ : ForcingFormula.Basic n) :
    ∃ A, ∀ p, E p A ↔ E p (v 33) ∧ ForcingAt v a φ p := by
  let ρ (i : Fin 40) := (i.castAdd n).castSucc
  let names (i : Fin n) := (i.natAdd 40).castSucc
  let params := Fin.addCases (motive := fun _ => D) v a
  let query := ForcingFormula.basic systemOrder hsBody ρ names (ρ 33) (Fin.last (40+n)) φ
  obtain ⟨A,read⟩ := source_subset hN query params (v 33)
  refine ⟨A,fun p => (read p).trans (and_congr Iff.rfl ?_)⟩
  change Source.Formula.Realize E (appendValue p params) query ↔ ForcingAt v a φ p
  simpa only [query,ForcingAt,ρ,names,params,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.addCases_left,Fin.addCases_right] using
    (ForcingFormula.basic_semantics (M := N) (appendValue p params) systemOrder hsBody ρ names (ρ 33) (Fin.last _) φ)

private theorem witness_set (hN : FirstOrder.Theory.Models N nativeZF) {n} (v : Fin 40 → D)
    (a : Fin n → D) (φ : ForcingFormula.Basic (n+1)) :
    ∃ A, ∀ p, E p A ↔ E p (v 33) ∧ ∃ x, HName v x ∧ ForcingAt v (appendValue x a) φ p := by
  let ρ (i : Fin 40) := (i.castAdd n).castSucc.castSucc
  let names : Fin (n+1) → Fin (40+n+2) :=
    Fin.lastCases (Fin.last (40+n+1)) (fun i => (i.natAdd 40).castSucc.castSucc)
  let pos := (Fin.last (40+n)).castSucc
  let params := Fin.addCases (motive := fun _ => D) v a
  let query := Source.Formula.ex ((MinimalPredicates.pred hsBody ρ (Fin.last (40+n+1))).conj
    (ForcingFormula.basic systemOrder hsBody ρ names (ρ 33) pos φ))
  obtain ⟨A,read⟩ := source_subset hN query params (v 33)
  refine ⟨A,fun p => (read p).trans (and_congr Iff.rfl ?_)⟩
  change (∃ x, Source.Formula.Realize E (appendValue x (appendValue p params)) _) ↔ _
  apply exists_congr
  intro x
  have nameValues : (fun i => appendValue x (appendValue p params) (names i)) = appendValue x a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [names,params,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.addCases_right]
  simp only [Source.Formula.Realize,ForcingClassEvaluation.predicate_semantics (M := N),
    ForcingFormula.basic_semantics (M := N),nameValues,ρ,pos,params,appendValue,Fin.lastCases_last,
    Fin.lastCases_castSucc,Fin.addCases_left]

/-- Apply the two dense-set laws to the original forcing formula and to
the original existential request with its hereditarily symmetric witness. -/
theorem ModelGeneric.forcing_neg (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → D} {G : D → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33)) {n}
    (a : Fin n → D) (φ : ForcingFormula.Basic n) :
    OnGeneric G (ForcingAt v a (.neg φ)) ↔ ¬ OnGeneric G (ForcingAt v a φ) := by
  obtain ⟨A,read⟩ := force_set hN v a φ
  exact (gen.truth_steps hN pre A read (fun _ _ => ForcingFormula.basic_mono hN pre φ a)).1

theorem ModelGeneric.forcing_ex (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → D} {G : D → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33)) {n}
    (a : Fin n → D) (φ : ForcingFormula.Basic (n+1)) :
    OnGeneric G (ForcingAt v a (.ex φ)) ↔ ∃ x, HName v x ∧ OnGeneric G (ForcingAt v (appendValue x a) φ) := by
  obtain ⟨A,read⟩ := witness_set hN v a φ
  have localWitness := (gen.truth_steps hN pre A read (by
    rintro p q hp hq qp ⟨x,hx,good⟩
    exact ⟨x,hx,ForcingFormula.basic_mono hN pre φ (appendValue x a) hp hq qp good⟩)).2
  constructor
  · intro yes
    obtain ⟨p,hp,x,hx,good⟩ := localWitness.mp yes
    exact ⟨x,hx,p,hp,good⟩
  · rintro ⟨x,hx,p,hp,good⟩
    exact localWitness.mpr ⟨p,hp,x,hx,good⟩

end GenericTruth


/-- Read the source's six forcing constructors in its original first-order language. -/
def basicSentence {n} : ForcingFormula.Basic n → Source.Formula n
  | .bot => .bot
  | .mem i j => .mem i j
  | .equal i j => .equal i j
  | .conj a b => (basicSentence a).conj (basicSentence b)
  | .neg a => (basicSentence a).neg
  | .ex a => .ex (basicSentence a)

private theorem extendRepresentatives {A B : Type u} {k} (rep : A → B → Prop) {a : Fin k → A} {c : Fin k → B}
    (h : ∀ i, rep (a i) (c i)) {x y} (new : rep x y) :
    ∀ i, rep (appendValue x a i) (appendValue y c i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [appendValue,Fin.lastCases_last] using new
  · simpa only [appendValue,Fin.lastCases_castSucc] using h j

attribute [local irreducible] isHS isClass meetsAtom in
set_option maxHeartbeats 800000 in
/-- The source quotient truth induction, over the actual set Q and its
membership graph R. Both existential directions use the very same filter. -/
theorem quotient_basic_truth {m} (g : Ground m) (env : SetTheory.Env V m)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (gen : ModelGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
      (groundParameters (g.map env.bound) inside) (fun p => (V).mem p.val (env.bound g.filter)))
    {Q R : (V).Domain} (carrier : ∀ C, (V).mem C Q ↔ hasRep hM (g.map env.bound) C)
    (edges : ∀ C B, (V).PairMember (KuratowskiZF.interpretation hM) C B R ↔ memRep hM (g.map env.bound) C B)
    {k} (φ : ForcingFormula.Basic k) (a : Fin k → {x // (V).mem x (env.bound g.carrier)})
    (C : Fin k → (V).Domain) (reps : ∀ i, isHS hM (g.map env.bound) (a i).val ∧
      isClass hM (g.map env.bound) (a i).val (C i)) :
    groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y R)
      C (basicSentence φ) ↔ OnGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
        (fun p => (V).mem p.val (env.bound g.filter)) (ForcingAt (groundParameters (g.map env.bound) inside) a φ) := by
  let s := g.map env.bound
  let v := groundParameters s inside
  have pre := core_preorder hN v core
  induction φ with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | mem i j =>
    have eqs := class_atoms hM s inside hN core gen.toDirectedConditions (a i) (a j) (C i) (C j)
      (reps i).1 (reps j).1 (reps i).2 (reps j).2
    exact ((edges (C i) (C j)).trans eqs.2).trans (filter_atom_correct hM s inside false (a i) (a j))
  | equal i j =>
    have eqs := class_atoms hM s inside hN core gen.toDirectedConditions (a i) (a j) (C i) (C j)
      (reps i).1 (reps j).1 (reps i).2 (reps j).2
    exact eqs.1.trans (filter_atom_correct hM s inside true (a i) (a j))
  | conj φ ψ ih jh =>
    simp only [basicSentence,groundValue,ih a C reps,jh a C reps]
    constructor
    · rintro ⟨⟨p,hp,hφ⟩,q,hq,hψ⟩
      obtain ⟨r,hr,rp,rq⟩ := gen.directed p hp q hq
      exact ⟨r,hr,ForcingFormula.basic_mono hN pre φ a (gen.condition p hp) (gen.condition r hr) rp hφ,
        ForcingFormula.basic_mono hN pre ψ a (gen.condition q hq) (gen.condition r hr) rq hψ⟩
    · rintro ⟨p,hp,l,r⟩
      exact ⟨⟨p,hp,l⟩,p,hp,r⟩
  | neg φ ih =>
    change (¬ _) ↔ _
    exact (not_congr (ih a C reps)).trans (gen.forcing_neg hN pre a φ).symm
  | ex φ ih =>
    refine Iff.trans ?_ (gen.forcing_ex hN pre a φ).symm
    constructor
    · rintro ⟨B,hB,yes⟩
      obtain ⟨x,hx,hn,hc⟩ := (carrier B).mp hB
      let t : {y // (V).mem y (env.bound g.carrier)} := ⟨x,hx⟩
      have pair : isHS hM s t.val ∧ isClass hM s t.val B := ⟨hn,hc⟩
      have next := extendRepresentatives (a := a) (c := C) (x := t) (y := B)
        (fun z c => isHS hM s z.val ∧ isClass hM s z.val c) reps pair
      exact ⟨t,(hs_correct hM s inside t).mp hn,(ih (appendValue t a) (appendValue B C) next).mp yes⟩
    · rintro ⟨x,hx,yes⟩
      have hn := (hs_correct hM s inside x).mpr hx
      obtain ⟨B,hc⟩ := makeClass hM g env x.val
      have pair : isHS hM s x.val ∧ isClass hM s x.val B := ⟨hn,hc⟩
      have next := extendRepresentatives (a := a) (c := C) (x := x) (y := B)
        (fun z c => isHS hM s z.val ∧ isClass hM s z.val c) reps pair
      exact ⟨B,(carrier B).mpr ⟨x.val,x.property,hn,hc⟩,(ih (appendValue x a) (appendValue B C) next).mpr yes⟩


private theorem normalize_truth {A : Type u} (U : A → Prop) (E : A → A → Prop) {k}
    (a : Fin k → A) (φ : Source.Formula k) :
    groundValue U E a (basicSentence (ForcingFormula.toBasic φ)) ↔ groundValue U E a φ := by
  classical
  induction φ with
  | bot | mem | equal => exact Iff.rfl
  | conj φ ψ ih jh => exact and_congr (ih a) (jh a)
  | imp φ ψ ih jh =>
    change (¬ (_ ∧ ¬ _)) ↔ (_ → _)
    rw [ih a,jh a]
    exact ⟨fun h x => Classical.byContradiction (fun y => h ⟨x,y⟩),fun h z => z.2 (h z.1)⟩
  | disj φ ψ ih jh =>
    change (¬ (¬ _ ∧ ¬ _)) ↔ (_ ∨ _)
    rw [ih a,jh a]
    exact ⟨fun h => Classical.byContradiction (fun no => h ⟨fun x => no (.inl x),fun y => no (.inr y)⟩),
      fun h z => h.elim z.1 z.2⟩
  | all φ ih =>
    change (¬ ∃ x, U x ∧ ¬ _) ↔ ∀ x, U x → _
    constructor
    · intro h x hx
      exact (ih (appendValue x a)).mp (Classical.byContradiction (fun no => h ⟨x,hx,no⟩))
    · rintro h ⟨x,hx,no⟩
      exact no ((ih (appendValue x a)).mpr (h x hx))
  | ex φ ih => exact exists_congr (fun x => and_congr Iff.rfl (ih (appendValue x a)))

/-- Equivalence for the whole original set language on the coded quotient. -/
theorem quotient_source_truth {m} (g : Ground m) (env : SetTheory.Env V m)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (gen : ModelGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
      (groundParameters (g.map env.bound) inside) (fun p => (V).mem p.val (env.bound g.filter)))
    {Q R : (V).Domain} (carrier : ∀ C, (V).mem C Q ↔ hasRep hM (g.map env.bound) C)
    (edges : ∀ C B, (V).PairMember (KuratowskiZF.interpretation hM) C B R ↔ memRep hM (g.map env.bound) C B)
    {k} (φ : Source.Formula k) (a : Fin k → {x // (V).mem x (env.bound g.carrier)})
    (C : Fin k → (V).Domain) (reps : ∀ i, isHS hM (g.map env.bound) (a i).val ∧
      isClass hM (g.map env.bound) (a i).val (C i)) :
    groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y R) C φ ↔
      ∃ p : {x // (V).mem x (env.bound g.carrier)}, (V).mem p.val (env.bound g.filter) ∧
        ForcingFormula.Force (M := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
          systemOrder hsBody (groundParameters (g.map env.bound) inside) a (groundParameters (g.map env.bound) inside 33) p φ :=
  (normalize_truth _ _ C φ).symm.trans
    (quotient_basic_truth hM g env inside hN core gen carrier edges (ForcingFormula.toBasic φ) a C reps)


/-- All entries, including the program, root and operand numbers, are
variables of the object language. -/
structure AtomInput (n : Nat) where
  omega : Fin n
  model : Fin n
  carrier : Fin n
  edges : Fin n
  code : Fin n
  length : Fin n
  program : Fin n
  root : Fin n
  node : Fin n
  left : Fin n
  right : Fin n
  space : Fin n
  assignment : Fin n
  nameA : Fin n
  nameB : Fin n
  classA : Fin n
  classB : Fin n

private def atomCodeBody {n} (g : Ground n) (d : AtomInput n) (eq : Bool) : Project.Formula 1 n :=
  let b (i : Fin n) : Project.Term n := .bound i
  let edge (i a r : Fin n) := Project.Formula.orderedPairMem pairConvention (b i) (b a) (b r)
  let assumptions : List (Project.Formula 1 n) := [
    atomicTruth g d.edges,
    SetTheory.Internal.smdl_m (𝒞 := pairConvention) (b d.model) (b d.carrier) (b d.edges),
    SetTheory.Internal.sformula_m (𝒞 := pairConvention) (b d.omega) (b d.code) (b d.length) (b d.program) (b d.root),
    Project.Formula.isFunctionSpace pairConvention (b d.space) (b d.omega) (b d.carrier),
    .mem (b d.assignment) (b d.space), edge d.root d.node d.program,
    SetTheory.Internal.sop_m (𝒞 := pairConvention) (if eq then 1 else 0) (b d.node) (b d.left) (b d.right),
    edge d.left d.classA d.assignment, edge d.right d.classB d.assignment,
    .mem (b d.nameA) (b g.carrier), hs g d.nameA, .mem (b d.nameB) (b g.carrier), hs g d.nameB,
    classAt g d.nameA d.classA, classAt g d.nameB d.classB]
  assumptions.foldr (.imp · ·) (.iff (SetTheory.Internal.satisfies_m (𝒞 := pairConvention) (b d.omega)
    (b d.model) (b d.code) (b d.assignment)) (atFilter eq g d.nameA d.nameB))

def atomCodeSentence {n} (g : Ground n) (d : AtomInput n) (eq : Bool) : Project.Sentence where
  formula := Project.Formula.forallClosure n (atomCodeBody g d eq)
  freeClosed := by simp -implicitDefEqProofs [atomCodeBody,Definitional.Formula.FreeClosed,
    Project.Formula.isFunctionSpace,SetTheory.Internal.satisfies_closed_l]

/-- The actual internal satisfaction predicate agrees with forcing at each
atomic root, even when its operand numbers are nonstandard. -/
theorem internal_atom_truth_kernel {n} (g : Ground n) (d : AtomInput n) (eq : Bool) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (atomCodeSentence g d eq)) := by
  apply ModelTransfer.derives
  intro M hM
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) (atomCodeSentence g d eq)]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  simp only [atomCodeBody,List.foldr,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,
    SetTheory.Internal.smdl_sat_l I,SetTheory.Internal.sformula_sat_l I zf.1,
    Project.Formula.satisfies_isFunctionSpace_iff I zf.1,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff I,SetTheory.Internal.sop_sat_l I,
    SetTheory.Internal.satisfies_sat_l I zf.1,atClass hM,atAtom hM,atHS hM,Project.Term.eval_bound]
  intro atoms model program space assignment row op left right a ha b hb ca cb
  simp only [atomicTruth,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_orderedPairMem_iff I,atHS hM,atAtom hM,atClass hM] at atoms
  have eqs := atoms (bound d.nameA) a ha (bound d.nameB) b hb (bound d.classA) (bound d.classB) ca cb
  obtain ⟨H,table⟩ := SetTheory.Internal.seval_exists_l I zf (bound d.carrier) (bound d.edges)
    (bound d.space) (bound d.program) program.2.1.2.1.1
  have decode := SetTheory.Internal.satisfies_decode_l I zf.1 model program space (f := bound d.assignment)
  cases eq
  · exact decode.trans ((SetTheory.Internal.ssat_rel_l I zf program.2.1 table row op space assignment left right).trans eqs.2)
  · exact decode.trans ((SetTheory.Internal.ssat_eq_l I zf program.2.1 table row op space assignment left right).trans eqs.1)


/-- A single internally constructed symmetric quotient realizes every source
target axiom and every externally indexed instance on this same forcing core. -/
theorem model_of_target_on_core {m} (g : Ground m) (env : SetTheory.Env V m)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (order : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct
      (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩))))
    (choice : ConstructionDirectedCardinality.Choice (M := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩))
    {w J : (V).Domain} (hw : (V).IsOmega w)
    (index : (V).IsSetInjectionFromTo (KuratowskiZF.interpretation hM) J (env.bound g.carrier) w) :
    ∃ P T G Q R c, Poset hM (g.map env.bound) P T ∧ GenericThrough.GroundFilter (KuratowskiZF.interpretation hM)
      (env.bound g.carrier) P T (env.bound g.relation) (env.bound (g.params 1)) G ∧
      SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hM) c Q R ∧
      (∀ C, (V).mem C Q ↔ hasRep hM ((g.up.useFilter 0).map (env.push G).bound) C) ∧
      (∀ A B, (V).PairMember (KuratowskiZF.interpretation hM) A B R ↔
        memRep hM ((g.up.useFilter 0).map (env.push G).bound) A B) ∧
      ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember (KuratowskiZF.interpretation hM) x y R)
          Fin.elim0 φ := by
  let s := g.map env.bound
  let v := groundParameters s inside
  have base : condition hM s (env.bound (g.params 1)) := ⟨inside 1,core_top hN v core⟩
  obtain ⟨P,T,G,poset,through⟩ := makeGeneric hM env g w J hw index (pre_of_core hM s inside hN core) base
  have generic := ground_filter_correct hM s inside poset through
  let f := g.up.useFilter 0
  let fenv := env.push G
  let root := v 1
  have hsRoot := (hs_correct hM (f.map fenv.bound) inside root).mpr (core_has_name hN v core)
  obtain ⟨Q,R,c,code,carrier,edges⟩ := build hM f fenv ⟨root.val,root.property,hsRoot⟩
  refine ⟨P,T,G,Q,R,c,poset,through,code,carrier,edges,?_⟩
  intro φ hφ
  have truth := quotient_source_truth hM f fenv inside hN core generic carrier edges φ Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i)
  refine truth.mpr ⟨root,through.1,?_⟩
  have forced := ForcingTargetTheory.forces_target hN order choice v core (core_top hN v core) φ hφ
  simpa only [hsBody,systemOrder,groundParameters,codedGround,s,v,root,f,fenv,Ground.useFilter,
    Ground.up,GroundData.map,SetTheory.Env.push,Fin.cases_succ] using! forced


def AssignmentReps (s : GroundData (V).Domain) (names classes : (V).Domain) : Prop :=
  ∀ j a C, (V).PairMember (KuratowskiZF.interpretation hM) j a names →
    (V).PairMember (KuratowskiZF.interpretation hM) j C classes → isHS hM s a ∧ isClass hM s a C

theorem update_reps (s : GroundData (V).Domain) {i names classes a C names' classes' : (V).Domain}
    (old : AssignmentReps hM s names classes) (name : isHS hM s a) (rep : isClass hM s a C)
    (nu : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) names i a names')
    (cu : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) classes i C classes') :
    AssignmentReps hM s names' classes' := by
  intro j b B jb jB
  rcases (nu.2 j b).mp jb with ⟨he,rfl⟩ | ⟨hne,jb⟩
  · rcases (cu.2 j B).mp jB with ⟨_,rfl⟩ | ⟨hne,_⟩
    · exact ⟨name,rep⟩
    · exact (hne he).elim
  · rcases (cu.2 j B).mp jB with ⟨he,_⟩ | ⟨_,jB⟩
    · exact (hne he).elim
    · exact old j b B jb jB

private def LocalNameWitness (s : GroundData (V).Domain) (i names : (V).Domain)
    (F : (V).Domain → (V).Domain → Prop) (p : (V).Domain) :=
  ∃ a u, (V).mem a s.carrier ∧ isHS hM s a ∧
    SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) names i a u ∧ F u p

/-- Existential induction at an arbitrary internal instruction. The induction
hypothesis is used only at the specified child and the updated assignments.
A is the ground separation set for its local witness request. -/
theorem coded_exists_truth_step {m} (g : Ground m) (env : SetTheory.Env V m)
    (inside : ∀ i, (V).mem (env.bound (g.params i)) (env.bound g.carrier))
    (hN : FirstOrder.Theory.Models (codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core hN (groundParameters (g.map env.bound) inside))
    (gen : ModelGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
      (groundParameters (g.map env.bound) inside) (fun p => (V).mem p.val (env.bound g.filter)))
    {w Q R space prog len H root c i j f names : (V).Domain}
    (carrier : ∀ C, (V).mem C Q ↔ hasRep hM (g.map env.bound) C)
    (program : SetTheory.Internal.Sfm_d (KuratowskiZF.interpretation hM) w len prog)
    (table : SetTheory.Internal.Seval_d (KuratowskiZF.interpretation hM) Q R space prog len H)
    (row : (V).PairMember (KuratowskiZF.interpretation hM) root c prog)
    (opcode : SetTheory.Internal.Sop_d (KuratowskiZF.interpretation hM) 3 c i j)
    (hi : (V).mem i w) (allEnv : (V).IsFunctionSpace (KuratowskiZF.interpretation hM) space w Q)
    (hf : (V).mem f space) (hn : (V).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) names w (env.bound g.carrier))
    (paired : AssignmentReps hM (g.map env.bound) names f)
    (F : (V).Domain → (V).Domain → Prop)
    (ih : ∀ u t, (V).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) u w (env.bound g.carrier) →
      (V).mem t space → AssignmentReps hM (g.map env.bound) u t →
      (SetTheory.Internal.Ssat_d (KuratowskiZF.interpretation hM) Q R space prog len j t ↔
       ∃ p : {p // (V).mem p (env.bound g.carrier)}, (V).mem p.val (env.bound g.filter) ∧ F u p.val))
    (A : {a // (V).mem a (env.bound g.carrier)})
    (fiber : ∀ p : {p // (V).mem p (env.bound g.carrier)},
      (V).PairMember (KuratowskiZF.interpretation hM) p.val A.val (env.bound g.relation) ↔
      (V).PairMember (KuratowskiZF.interpretation hM) p.val (env.bound (g.params 33)) (env.bound g.relation) ∧
        LocalNameWitness hM (g.map env.bound) i names F p.val)
    (mono : ∀ u (p q : {p // (V).mem p (env.bound g.carrier)}),
      (V).PairMember (KuratowskiZF.interpretation hM) p.val (env.bound (g.params 33)) (env.bound g.relation) →
      (V).PairMember (KuratowskiZF.interpretation hM) q.val (env.bound (g.params 33)) (env.bound g.relation) →
      Below (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
        (groundParameters (g.map env.bound) inside) q p → F u p.val → F u q.val) :
    SetTheory.Internal.Ssat_d (KuratowskiZF.interpretation hM) Q R space prog len root f ↔
      OnGeneric (N := codedGround hM (g.map env.bound) ⟨env.bound (g.params 1),inside 1⟩)
        (fun p => (V).mem p.val (env.bound g.filter))
        (DenseBelow (groundParameters (g.map env.bound) inside)
          (fun p => LocalNameWitness hM (g.map env.bound) i names F p.val)) := by
  let s := g.map env.bound
  let v := groundParameters s inside
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  have logic := SetTheory.Internal.ssat_exists_l I zf program table row opcode hf
  have request := (gen.truth_steps hN (core_preorder hN v core) A fiber (by
    rintro p q hp hq qp ⟨a,u,ha,hs,nu,good⟩
    exact ⟨a,u,ha,hs,nu,mono u p q hp hq qp good⟩)).2
  refine logic.trans (Iff.trans ?_ request.symm)
  constructor
  · rintro ⟨C,t,hC,cu,child⟩
    obtain ⟨a,ha,hs,rep⟩ := (carrier C).mp hC
    obtain ⟨u,nu,hu⟩ := SetTheory.Internal.senv_update_exists_l I zf hn hi ha
    have ht := (allEnv t).mpr (cu.function_l I ((allEnv f).mp hf) hi hC)
    obtain ⟨p,hp,hit⟩ := (ih u t hu ht (update_reps hM s paired hs rep nu cu)).mp child
    exact ⟨p,hp,a,u,ha,hs,nu,hit⟩
  · rintro ⟨p,hp,a,u,ha,hs,nu,hit⟩
    obtain ⟨C,rep⟩ := makeClass hM g env a
    have hC := (carrier C).mpr ⟨a,ha,hs,rep⟩
    obtain ⟨t,cu,ht⟩ := SetTheory.Internal.senv_update_exists_l I zf ((allEnv f).mp hf) hi hC
    have child := (ih u t (nu.function_l I hn hi ha) ((allEnv t).mpr ht)
      (update_reps hM s paired hs rep nu cu)).mpr ⟨p,hp,hit⟩
    exact ⟨C,t,hC,cu,child⟩


/-- The NOR instruction uses one decision in the same filter. Its decision
set exists in the ground as the union of the two operand fibers. -/
theorem coded_nor_truth_step {N : FirstOrder.Structure.{0,0,0,u} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    {v : Fin 40 → N.Carrier .set} {G : N.Carrier .set → Prop} (gen : ModelGeneric v G)
    (pre : ForcingAtomicBasic.PreorderOn systemOrder v (v 33))
    {w Q R space prog len H root c i j f : (V).Domain}
    (program : SetTheory.Internal.Sfm_d (KuratowskiZF.interpretation hM) w len prog)
    (table : SetTheory.Internal.Seval_d (KuratowskiZF.interpretation hM) Q R space prog len H)
    (row : (V).PairMember (KuratowskiZF.interpretation hM) root c prog)
    (opcode : SetTheory.Internal.Sop_d (KuratowskiZF.interpretation hM) 2 c i j) (hf : (V).mem f space)
    {L B : N.Carrier .set → Prop} (lset bset : N.Carrier .set)
    (readL : ∀ p, (Project.FirstOrderSemantics.reduct N).mem p lset ↔ (Project.FirstOrderSemantics.reduct N).mem p (v 33) ∧ L p)
    (readB : ∀ p, (Project.FirstOrderSemantics.reduct N).mem p bset ↔ (Project.FirstOrderSemantics.reduct N).mem p (v 33) ∧ B p)
    (monoL : ∀ p q, (Project.FirstOrderSemantics.reduct N).mem p (v 33) →
      (Project.FirstOrderSemantics.reduct N).mem q (v 33) → Below v q p → L p → L q)
    (monoB : ∀ p q, (Project.FirstOrderSemantics.reduct N).mem p (v 33) →
      (Project.FirstOrderSemantics.reduct N).mem q (v 33) → Below v q p → B p → B q)
    (left : SetTheory.Internal.Ssat_d (KuratowskiZF.interpretation hM) Q R space prog len i f ↔ OnGeneric G L)
    (right : SetTheory.Internal.Ssat_d (KuratowskiZF.interpretation hM) Q R space prog len j f ↔ OnGeneric G B) :
    SetTheory.Internal.Ssat_d (KuratowskiZF.interpretation hM) Q R space prog len root f ↔
      OnGeneric G (NoExtension v (fun p => L p ∨ B p)) := by
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨A,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)) lset bset
  have fiber p : (Project.FirstOrderSemantics.reduct N).mem p A ↔
      (Project.FirstOrderSemantics.reduct N).mem p (v 33) ∧ (L p ∨ B p) := by
    rw [union p,readL p,readB p,and_or_left]
  have neg := (gen.truth_steps hN pre A fiber (fun p q hp hq qp => Or.imp (monoL p q hp hq qp) (monoB p q hp hq qp))).1
  have anyHit : OnGeneric G (fun p => L p ∨ B p) ↔ OnGeneric G L ∨ OnGeneric G B := by
    constructor
    · rintro ⟨p,hp,a|b⟩
      · exact Or.inl ⟨p,hp,a⟩
      · exact Or.inr ⟨p,hp,b⟩
    · rintro (⟨p,hp,a⟩ | ⟨p,hp,b⟩)
      · exact ⟨p,hp,Or.inl a⟩
      · exact ⟨p,hp,Or.inr b⟩
  exact (SetTheory.Internal.ssat_nor_l I zf program table row opcode hf).trans
    ((not_congr ((or_congr left right).trans anyHit.symm)).trans neg.symm)

end PPAC.Migration.SymmetricQuotient
