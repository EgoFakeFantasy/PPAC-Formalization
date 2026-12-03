import PPAC.Migration.CheckerQuotient
import PPAC.Migration.CheckerSchemaInduction
import PPAC.Migration.CheckerPhysicalInduction
import PPAC.Migration.HenkinUniversalTruth
import PPAC.Migration.CheckerGroundInstance
import PPAC.Migration.CheckerCollectionProjection
import PPAC.Migration.CheckerSeparationCompiler
import PPAC.Migration.ForcingFilterParameters
import PPAC.Migration.HenkinNameList
import PPAC.Migration.ConstructibleAssignmentCode
import PPAC.Migration.CheckerPointOpening
import PPAC.Migration.CheckerPointMembership
import PPAC.Migration.CheckerGuardColumns
import PPAC.Migration.CheckerNamedOpening
import PPAC.Migration.CheckerUnaryQuery
import PPAC.Migration.CheckerFilterProjection
import PPAC.Migration.CheckerGuardAssignment
import PPAC.Migration.CheckerForcingAgreement
import PPAC.Migration.CheckerNegativeForcing
import PPAC.Migration.CheckerQuantifiedForcing
import PPAC.Migration.CheckerCompactSchema
import PPAC.Migration.CheckerRowDensity
import PPAC.Migration.CheckerRowSymmetry
import PPAC.Migration.CheckerGroundDecisions
import PPAC.Migration.CheckerForcingConnectives
import PPAC.Migration.ForcingCollectionPoint

namespace PPAC.Migration.CheckerSeparation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalForcingTable InternalQuotientTruth ProgramRequests CheckerProgram
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

def nameTest (g : GroundData (V).Domain) (Y f i a : (V).Domain) :=
  ∃ f', SetTheory.Internal.Senv_update_d I f i a f' ∧ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f' p Y

def rowAgrees (g : GroundData (V).Domain) (w z b n c E T Y : (V).Domain) :=
  ∀ f, (V).mem f E → Eventually I w f (g.params 1) → ∀ t, (V).mem t T → AssignmentReps hM g f t →
    (Read (M := M) true w z b z n c t ↔ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y)

private theorem test_at_name {g w z b n c Q E T Y f t i a C}
    (ow : (V).IsOmega w) (hi : (V).mem i w)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I T w Q)
    (hf : (V).mem f E) (finite : Eventually I w f (g.params 1)) (ht : (V).mem t T) (reps : AssignmentReps hM g f t)
    (row : rowAgrees hM g w z b n c E T Y)
    (ha : (V).mem a g.carrier) (hs : isHS hM g a) (hC : (V).mem C Q) (rep : isClass hM g a C) :
    classTest hM w z b n c t i C ↔ nameTest hM g Y f i a := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have fn := (ns f).mp hf
  have ct := (cs t).mp ht
  have each {f' t'} (nf : SetTheory.Internal.Senv_update_d I f i a f') (nt : SetTheory.Internal.Senv_update_d I t i C t') :=
    row f' ((ns f').mpr (nf.function_l I fn hi ha)) (eventually_update I zf ow hi finite nf) t'
      ((cs t').mpr (nt.function_l I ct hi hC)) (update_reps hM g reps hs rep nf nt)
  constructor
  · rintro ⟨t',tc,hit⟩
    obtain ⟨f',nf,_⟩ := SetTheory.Internal.senv_update_exists_l I zf fn hi ha
    exact ⟨f',nf,(each nf tc).mp hit⟩
  · rintro ⟨f',nf,hit⟩
    obtain ⟨t',tc,_⟩ := SetTheory.Internal.senv_update_exists_l I zf ct hi hC
    exact ⟨t',tc,(each nf tc).mpr hit⟩

/-- Conditions read from an original program in the one generic filter. -/
def genericHit (g : GroundData (V).Domain) (f Y : (V).Domain) :=
  ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y

def CompoundRows (w z b n : (V).Domain) (g : GroundData (V).Domain) (c E T Y : (V).Domain) :=
  (∀ kind x y, HenkinBinary.Head (M := M) kind w x y n →
    ∃ L R, rowAgrees hM g w z b x c E T L ∧ rowAgrees hM g w z b y c E T R ∧
      ∀ f, (V).mem f E → Eventually I w f (g.params 1) → ∀ t, (V).mem t T → AssignmentReps hM g f t →
        (genericHit hM g f Y ↔ ForcingSeparationTrace.binaryTruth kind (genericHit hM g f L) (genericHit hM g f R))) ∧
  (∀ x, HenkinExistential.Head (M := M) w x n → ∃ D child, (V).SuccessorOf D b ∧ rowAgrees hM g w z D x c E T child ∧
    ∀ f, (V).mem f E → Eventually I w f (g.params 1) → ∀ t, (V).mem t T → AssignmentReps hM g f t →
      (genericHit hM g f Y ↔ ∃ a, (V).mem a g.carrier ∧ isHS hM g a ∧ nameTest hM g child f b a))

private theorem compound_rows {w z Q B c E T Y b n} {g : GroundData (V).Domain} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ a, ¬ (V).mem a z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (named : NamedQuotient hM g Q B)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I T w Q)
    (rows : ∀ d k, HenkinRebase.Typed (M := M) w d z k → ∃ S, rowAgrees hM g w z d k c E T S)
    (row : rowAgrees hM g w z b n c E T Y) : CompoundRows hM w z b n g c E T Y := by
  constructor
  · intro kind x y head
    obtain ⟨tx,ty⟩ := CheckerPointOpening.binary_types hM kind ow head typed
    obtain ⟨L,left⟩ := rows b x tx
    obtain ⟨R,right⟩ := rows b y ty
    refine ⟨L,R,left,right,?_⟩
    intro f hf tail t ht reps
    exact (row f hf tail t ht reps).symm.trans ((CheckerQuotient.binary_reading hM kind ow ez typed head model ((cs t).mp ht)).trans
      (ForcingSeparationTrace.binary_truth_congr kind (left f hf tail t ht reps) (right f hf tail t ht reps)))
  · intro x head
    obtain ⟨D,succ⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) b
    obtain ⟨C,child⟩ := rows D x (HenkinQuotientTruth.quantified_body_type hM false ow succ head typed)
    refine ⟨D,C,succ,child,?_⟩
    intro f hf tail t ht reps
    have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
    let v : Fin 4 → (V).Domain := HenkinAtoms.cons w (HenkinAtoms.cons b (HenkinAtoms.cons z (HenkinAtoms.cons n Fin.elim0)))
    have bw : (V).mem b w := SourceInterpretation.read v (Source.Derives.conjL (Source.Derives.conjR (Internal.FormulaCodeProperties.guards
      0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)))))
    have shift {a A} (ha : (V).mem a g.carrier) (hs : isHS hM g a) (ac : isClass hM g a A) :=
      test_at_name hM hw bw ns cs hf tail ht reps child ha hs ((named.carrier A).mpr ⟨a,ha,hs,ac⟩) ac
    refine (row f hf tail t ht reps).symm.trans ((CheckerQuotient.exists_reading hM ow ez typed succ head model ((cs t).mp ht)).trans ?_)
    constructor
    · rintro ⟨A,t',hA,update,hit⟩
      obtain ⟨a,ha,hs,ac⟩ := (named.carrier A).mp hA
      exact ⟨a,ha,hs,(shift ha hs ac).mp ⟨t',update,hit⟩⟩
    · rintro ⟨a,ha,hs,hit⟩
      obtain ⟨A,ac⟩ := named.classes a
      obtain ⟨t',update,read⟩ := (shift ha hs ac).mpr hit
      exact ⟨A,t',(named.carrier A).mpr ⟨a,ha,hs,ac⟩,update,read⟩

/-- Exact name condition for separation, for every internally typed matrix.
Both sides use the same generic filter, including for nonstandard matrices
and parameter sequences. -/
theorem name_criterion {g w z b n Q B c E T Y f t i parent A}
    (ow : (V).IsOmega w) (hi : (V).mem i w) (named : NamedQuotient hM g Q B)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I T w Q)
    (hf : (V).mem f E) (finite : Eventually I w f (g.params 1)) (ht : (V).mem t T) (reps : AssignmentReps hM g f t)
    (row : rowAgrees hM g w z b n c E T Y)
    (hp : (V).mem parent g.carrier) (sym : isHS hM g parent) (atParent : isClass hM g parent A) :
    (∃ D, (V).mem D Q ∧ ∀ C, (V).mem C Q → ((V).PairMember I C D B ↔
      (V).PairMember I C A B ∧ classTest hM w z b n c t i C)) ↔
    ∃ name, (V).mem name g.carrier ∧ isHS hM g name ∧ ∀ a, (V).mem a g.carrier → isHS hM g a →
      (meetsAtom hM g false a name ↔ meetsAtom hM g false a parent ∧ nameTest hM g Y f i a) := by
  have atPair {name D a C} (hn : (V).mem name g.carrier) (sn : isHS hM g name) (nd : isClass hM g name D)
      (ha : (V).mem a g.carrier) (sa : isHS hM g a) (ac : isClass hM g a C) :
      ((V).PairMember I C D B ↔ (V).PairMember I C A B ∧ classTest hM w z b n c t i C) ↔
      (meetsAtom hM g false a name ↔ meetsAtom hM g false a parent ∧ nameTest hM g Y f i a) := by
    have hc := (named.carrier C).mpr ⟨a,ha,sa,ac⟩
    exact iff_congr (named.atoms a ha sa name hn sn C D ac nd).2 (and_congr
      (named.atoms a ha sa parent hp sym C A ac atParent).2
      (test_at_name hM ow hi ns cs hf finite ht reps row ha sa hc ac))
  constructor
  · rintro ⟨D,hd,filter⟩
    obtain ⟨name,hn,sn,nd⟩ := (named.carrier D).mp hd
    refine ⟨name,hn,sn,?_⟩
    intro a ha sa
    obtain ⟨C,ac⟩ := named.classes a
    exact (atPair hn sn nd ha sa ac).mp (filter C ((named.carrier C).mpr ⟨a,ha,sa,ac⟩))
  · rintro ⟨name,hn,sn,filter⟩
    obtain ⟨D,nd⟩ := named.classes name
    refine ⟨D,(named.carrier D).mpr ⟨name,hn,sn,nd⟩,?_⟩
    intro C hc
    obtain ⟨a,ha,sa,ac⟩ := (named.carrier C).mp hc
    exact (atPair hn sn nd ha sa ac).mpr (filter a ha sa)

/-- The filter equation only needs to hold on the original generic. A
witness to parent membership supplies an actual child entry. Directedness
then puts the atomic test and the matrix test at one condition. -/
theorem separation_from_entries {g : GroundData (V).Domain} {w z b n Q B c E T Y f t i A P R}
    (ok : ∀ j, (V).mem (g.params j) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) (pos : Poset hM g P R)
    (generic : GenericThrough.GroundFilter I g.carrier P R g.relation (g.params 1) g.filter)
    (ow : (V).IsOmega w) (iw : (V).mem i w) (named : NamedQuotient hM g Q B)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I T w Q)
    (hf : (V).mem f E) (finite : Eventually I w f (g.params 1)) (ht : (V).mem t T) (reps : AssignmentReps hM g f t)
    (row : rowAgrees hM g w z b n c E T Y) (regular : CheckerRowDensity.Conditions hM P R E Y)
    (parent name : {a // (V).mem a g.carrier}) (hp : isHS hM g parent.val) (hn : isHS hM g name.val)
    (par : isClass hM g parent.val A)
    (point : ∀ child p : {a // (V).mem a g.carrier}, (V).mem p.val g.filter →
      let N := codedGround hM g ⟨g.params 1,ok 1⟩
      YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember N child p name ↔
        (∃ old, YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember N child old parent) ∧
        RawAtom hM g false child.val parent.val p.val ∧
        ∃ updated, SetTheory.Internal.Senv_update_d I f i child.val updated ∧ (V).PairMember I updated p.val Y) :
    ∃ D, (V).mem D Q ∧ ∀ C, (V).mem C Q → ((V).PairMember I C D B ↔
      (V).PairMember I C A B ∧ classTest hM w z b n c t i C) := by
  let N := codedGround hM g ⟨g.params 1,ok 1⟩
  let ps := groundParameters g ok
  have oldHS := (ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho 34 35 parent).mp
    ((hs_correct hM g ok parent).mp hp)
  have childHS {child old : N.Carrier .set} (edge :
      YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember N child old parent) :=
    (hs_correct hM g ok child).mpr ((ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho
      34 35 child).mpr (ForcingHS.child oldHS edge))
  have sameTest (x child : N.Carrier .set) (sx : isHS hM g x.val) (sc : isHS hM g child.val)
      (eq : meetsAtom hM g true x.val child.val) :
      nameTest hM g Y f i x.val ↔ nameTest hM g Y f i child.val := by
    obtain ⟨C,xc⟩ := named.classes x.val
    obtain ⟨D,cd⟩ := named.classes child.val
    have same := (named.atoms x.val x.property sx child.val child.property sc C D xc cd).1.mpr eq
    rw [← same] at cd
    have inQ := (named.carrier C).mpr ⟨x.val,x.property,sx,xc⟩
    exact (test_at_name hM ow iw ns cs hf finite ht reps row x.property sx inQ xc).symm.trans
      (test_at_name hM ow iw ns cs hf finite ht reps row child.property sc inQ cd)
  apply (name_criterion hM ow iw named ns cs hf finite ht reps row parent.property hp par).mpr
  refine ⟨name.val,name.property,hn,?_⟩
  intro x hx sx
  let a : N.Carrier .set := ⟨x,hx⟩
  have member (y : N.Carrier .set) := name_entries hM ok zf core pos generic a y
  constructor
  · intro hit
    obtain ⟨child,p,edge,gp,eq⟩ := (member name).mp hit
    obtain ⟨⟨old,entry⟩,atom,state,change,yes⟩ := (point child p gp).mp edge
    obtain ⟨C,xc⟩ := named.classes x
    obtain ⟨D,cd⟩ := named.classes child.val
    have sc := childHS entry
    have same := (named.atoms x hx sx child.val child.property sc C D xc cd).1.mpr eq
    rw [← same] at cd
    have memberC := (named.atoms child.val child.property sc parent.val parent.property hp C A cd par).2.mpr
      ⟨p.val,gp,p.property,atom⟩
    exact ⟨(named.atoms x hx sx parent.val parent.property hp C A xc par).2.mp memberC,
      (sameTest a child sx sc eq).mpr ⟨state,change,p.val,gp,yes⟩⟩
  · rintro ⟨oldMember,yes⟩
    obtain ⟨child,old,edge,go,eq⟩ := (member parent).mp oldMember
    obtain ⟨state,upd,p,gp,hit⟩ := (sameTest a child sx (childHS edge) eq).mp yes
    obtain ⟨s,gs,so,sp⟩ := generic.2.2.2.1 old.val go p gp
    have cond := generic.2.1 s gs
    have sc := (pos.1 s).mp cond
    let q : N.Carrier .set := ⟨s,sc.1⟩
    have pre := core_preorder zf ps core
    have oldC := ((pos.1 old.val).mp (generic.2.1 old.val go)).2
    have below := (below_correct hM g ok q old).mp (((pos.2 s old.val).mp so).2.2)
    have atom := (atomic_on_name hM g ok false child parent q).mpr
      (ForcingAtomicBasic.mem_of_edge_eq zf (x := child) (y := parent) (nu := child) (p := q) (r := old) pre oldC below edge
        (ForcingAtomicBasic.eq_refl zf pre child q sc.2))
    have inside := (ns state).mpr (upd.function_l I ((ns f).mp hf) iw child.property)
    have root := (regular state inside p (generic.2.1 p gp)).1 s cond sp hit
    exact (member name).mpr ⟨child,q,(point child q gs).mpr ⟨⟨old,edge⟩,atom,state,upd,root⟩,gs,eq⟩

private theorem class_test_at {w z b n c t i C u} (upd : SetTheory.Internal.Senv_update_d I t i C u) :
    classTest hM w z b n c t i C ↔ Read (M := M) true w z b z n c u := by
  refine ⟨?_,fun hit => ⟨u,upd,hit⟩⟩
  rintro ⟨v,other,hit⟩
  exact (SetTheory.Internal.senv_update_unique_l I (ModelTransfer.extensionality hM) other upd) ▸ hit

private theorem class_test_binary {w z b n Q B c t i C x y} (kind : Fin 4)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : HenkinBinary.Head (M := M) kind w x y n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (tf : (V).IsSetFunctionFromTo I t w Q)
    (iw : (V).mem i w) (inside : (V).mem C Q) :
    classTest hM w z b n c t i C ↔ ForcingSeparationTrace.binaryTruth kind
      (classTest hM w z b x c t i C) (classTest hM w z b y c t i C) := by
  obtain ⟨u,upd,fn⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) tf iw inside
  exact (class_test_at hM upd).trans ((CheckerQuotient.binary_reading hM kind ow ez typed head model fn).trans
    (ForcingSeparationTrace.binary_truth_congr kind (class_test_at hM upd).symm (class_test_at hM upd).symm))

private theorem fixed_cut {Q B} (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
    groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ)
    {k} (phi : Source.Formula (k+1)) (v : Fin k → {x // (V).mem x Q}) (A : {x // (V).mem x Q}) :
    ∃ D : {x // (V).mem x Q}, ∀ C : {x // (V).mem x Q}, (V).PairMember I C.val D.val B ↔
      (V).PairMember I C.val A.val B ∧ Source.Formula.Realize (fun x y : {x // (V).mem x Q} =>
        (V).PairMember I x.val y.val B) (Fin.lastCases C v) phi := by
  let E := fun x y => (V).PairMember I x y B
  let U := fun x => (V).mem x Q
  let empty : Fin 0 → {x // U x} := Fin.elim0
  let sentence := Source.SetLanguage.separation phi
  have read := valueOnCarrier U E empty sentence
  have e : (fun i => (empty i).val) = Fin.elim0 := funext (fun i => i.elim0)
  rw [e] at read
  exact (GodelDefOutput.separation_semantics _ phi).mp (read.mp (standard sentence (Or.inl (.separation phi)))) v A

/-- Take the two actual separated subsets of this parent, then use the
source's fixed Boolean membership test inside the very same quotient. -/
theorem binary_separation {g : GroundData (V).Domain} {w z b n Q B c E T x y} (kind : Fin 4)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : HenkinBinary.Head (M := M) kind w x y n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I T w Q)
    (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
      groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ)
    (left : SeparationAt hM w z b x Q B c E T g) (right : SeparationAt hM w z b y Q B c E T g) :
    SeparationAt hM w z b n Q B c E T g := by
  intro f hf tail t ht rep i iw A inQ
  obtain ⟨L,hL,atLeft⟩ := left f hf tail t ht rep i iw A inQ
  obtain ⟨R,hR,atRight⟩ := right f hf tail t ht rep i iw A inQ
  let vals : Fin 2 → {u // (V).mem u Q} := Fin.cases ⟨L,hL⟩ (fun _ => ⟨R,hR⟩)
  let rel := fun x y : {u // (V).mem u Q} => (V).PairMember I x.val y.val B
  let test := ForcingSeparationTrace.assignmentBinary kind (.mem (2 : Fin 3) 0) (.mem 2 1)
  obtain ⟨D,read⟩ := fixed_cut hM standard test vals ⟨A,inQ⟩
  refine ⟨D.val,D.property,?_⟩
  intro C hc
  let child : {u // (V).mem u Q} := ⟨C,hc⟩
  refine (read child).trans (and_congr_right fun memA => ?_)
  have bit := ForcingSeparationTrace.assignment_binary_realizes rel (Fin.lastCases child vals) kind (.mem (2 : Fin 3) 0) (.mem 2 1)
  have le : (V).PairMember I C L B ↔ classTest hM w z b x c t i C :=
    (atLeft C hc).trans ⟨And.right,fun h => ⟨memA,h⟩⟩
  have ri : (V).PairMember I C R B ↔ classTest hM w z b y c t i C :=
    (atRight C hc).trans ⟨And.right,fun h => ⟨memA,h⟩⟩
  exact bit.trans ((ForcingSeparationTrace.binary_truth_congr kind le ri).trans
    (class_test_binary hM kind ow ez typed head model ((space t).mp ht) iw hc).symm)

private theorem negation_separation {g : GroundData (V).Domain} {w z b n Q B c E T x}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : CheckerQuotient.NegationHead (M := M) w x n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I T w Q)
    (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
      groundValue (fun y => (V).mem y Q) (fun y u => (V).PairMember I y u B) Fin.elim0 φ)
    (body : SeparationAt hM w z b x Q B c E T g) : SeparationAt hM w z b n Q B c E T g := by
  intro f hf tail t ht rep i iw A ha
  obtain ⟨L,hl,child⟩ := body f hf tail t ht rep i iw A ha
  let vals : Fin 1 → {y // (V).mem y Q} := fun _ => ⟨L,hl⟩
  obtain ⟨D,read⟩ := fixed_cut hM standard (Source.Formula.mem (1 : Fin 2) 0).neg vals ⟨A,ha⟩
  refine ⟨D.val,D.property,?_⟩
  intro C hc
  obtain ⟨u,upd,fn⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ((space t).mp ht) iw hc
  have atNeg := (class_test_at (n := n) hM upd).trans ((CheckerQuotient.negation_reading hM ow ez typed head model fn).trans
    (not_congr (class_test_at (n := x) hM upd).symm))
  refine (read ⟨C,hc⟩).trans (and_congr_right fun member => ?_)
  have atL : (V).PairMember I C L B ↔ classTest hM w z b x c t i C :=
    (child C hc).trans ⟨And.right,fun hits => ⟨member,hits⟩⟩
  exact (not_congr atL).trans atNeg.symm

theorem constant_reading {w z b n Q B c t} (value : Bool) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ y, ¬ (V).mem y z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (head : HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant value) w n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ value = true := by
  let v := HenkinAtoms.cons w <| HenkinAtoms.cons z <| HenkinAtoms.cons b <| HenkinAtoms.cons n <|
    HenkinAtoms.cons Q <| HenkinAtoms.cons B <| HenkinAtoms.cons c <| HenkinAtoms.cons t Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt 0 4 5 6 7) :=
    .hyp ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hM 0 4 5 6 7 v).mpr ⟨model,fn⟩)
  cases value with
  | false =>
    refine ⟨fun h => False.elim ?_,fun h => by cases h⟩
    exact SourceInterpretation.read v (CheckerModel.false_read zf 0 1 2 1 3 4 5 6 7 omega
      (.hyp ((HenkinAxioms.quote_at v (CheckerForcingConnectives.constant false) 0 3).mpr head)) input
      (.hyp ((read_at v true 0 1 2 1 3 6 7).mpr h)))
  | true =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    have total := SourceInterpretation.read v (CheckerDecision.total zf 0 1 2 3 6 7 omega (.hyp ez)
      (.hyp ((HenkinRebase.typed_at v 0 2 1 3).mpr typed)))
    rcases total with pos | neg
    · exact (read_at v true 0 1 2 1 3 6 7).mp pos
    · exact False.elim (SourceInterpretation.read v (CheckerConstant.no_false_truth zf 0 1 2 1 3 4 5 6 7 omega
        (.hyp ((HenkinAxioms.quote_at v (CheckerForcingConnectives.constant true) 0 3).mpr head)) input (.hyp neg)))

private theorem constant_separation {g : GroundData (V).Domain} {w z b n Q B c E T} (value : Bool)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (head : HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant value) w n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I T w Q)
    (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
      groundValue (fun y => (V).mem y Q) (fun y u => (V).PairMember I y u B) Fin.elim0 φ) :
    SeparationAt hM w z b n Q B c E T g := by
  intro _ _ _ t ht _ i iw A ha
  let test : Source.Formula 1 := if value then .equal 0 0 else .bot
  obtain ⟨D,read⟩ := fixed_cut hM standard (k := 0) test Fin.elim0 ⟨A,ha⟩
  refine ⟨D.val,D.property,?_⟩
  intro C hc
  obtain ⟨u,upd,fn⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ((space t).mp ht) iw hc
  have bit := (class_test_at hM upd).trans (constant_reading hM value ow ez typed head model fn)
  refine (read ⟨C,hc⟩).trans (and_congr Iff.rfl (Iff.trans ?_ bit.symm))
  cases value <;> simp [test,Source.Formula.Realize]

private theorem atomic_separation {g : GroundData (V).Domain} {w z b n Q B c E T Y P R}
    (ok : ∀ j, (V).mem (g.params j) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) (pos : Poset hM g P R)
    (generic : GenericThrough.GroundFilter I g.carrier P R g.relation (g.params 1) g.filter)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (named : NamedQuotient hM g Q B)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I T w Q)
    (matrix : CheckerQuotient.MatrixHistory hM g w z b n E P R Y)
    (row : rowAgrees hM g w z b n c E T Y) (eq : Bool) {x y} (head : CheckerAtomEvaluation.Head (M := M) eq w x y n) :
    SeparationAt hM w z b n Q B c E T g := by
  intro f hf finite t ht reps i iw A inQ
  obtain ⟨a,ha,hs,cls⟩ := (named.carrier A).mp inQ
  let parent : {u // (V).mem u g.carrier} := ⟨a,ha⟩
  have fn := (ns f).mp hf
  have allNames (j u) (found : (V).PairMember I j u f) : isHS hM g u := by
    obtain ⟨C,_,value⟩ := ((cs t).mp ht).2.2 j (fn.input_mem_of_pairMember found)
    exact (reps j u C found value).1
  obtain ⟨name,sym,edges⟩ := CheckerForcingAgreement.atom_name hM ok parent hs zf core pos ow matrix ns fn allNames iw eq head
  have omega := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have regular := CheckerRowDensity.matrix hM omega ok zf core pos ns matrix
  exact separation_from_entries hM ok zf core pos generic omega iw named ns cs hf finite ht reps row regular
    parent name hs sym cls (fun child p gp => edges child p (generic.2.1 p.val gp))

section GroundWitness
open Internal ForcingFilterAssignment HenkinExistentialTruth HenkinRelations HenkinCongruence HenkinAtoms
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain ForcingTargetTheory.constructibleOrder
set_option maxHeartbeats 1000000
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem apply_checked {w z F H P T X E R b g n} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (tg : HenkinRebase.Typed (M := M) w z b g) (tn : HenkinRebase.Typed (M := M) w z b n)
    (pr : HenkinTrajectory.Consequence (M := M) w z b g n) (hg : (V).PairMember I b g T) : (V).PairMember I b n T := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: g ::: n ::: Fin.elim0
  obtain ⟨k,hd,checked⟩ := (HenkinTrajectory.consequence_at v 0 1 2 3 4).mpr pr
  let e := Fin.lastCases (motive := fun _ => (V).Domain) k v
  let r := @Fin.castSucc 5
  let i := Fin.last 5
  let zf := SourceInterpretation.zf hM e
  have left : Source.Derives (SourceInterpretation.valuation (V).mem e) (FormulaCodeSyntax.formulaCode (r 0) (r 3) (r 1) (r 2)) :=
    .hyp ((HenkinRebase.typed_at e (r 0) (r 1) (r 2) (r 3)).mpr (by simp only [e,r,Fin.lastCases_castSucc]; exact tg))
  have right : Source.Derives _ (FormulaCodeSyntax.formulaCode (r 0) (r 4) (r 1) (r 2)) :=
    Source.Derives.hyp ((HenkinRebase.typed_at e (r 0) (r 1) (r 2) (r 4)).mpr (by simp only [e,r,Fin.lastCases_castSucc]; exact tn))
  have law := FormulaCodeKnownLogical.binary2_iff zf (r 0) (r 1) (r 2) (r 3) (r 4) i
    (.hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr (by simp only [e,r,Fin.lastCases_castSucc]; exact d.omega))) (.hyp hd)
  have tk := (HenkinRebase.typed_at e (r 0) (r 1) (r 2) i).mp (SourceInterpretation.read e
    (.impE (.conjR law) (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ left)) (.conjI left right))))
  have head := (HenkinBinary.head_at e 2 (r 0) (r 3) (r 4) i).mp hd
  have proof := (HenkinAssignment.proven_at e (r 0) (r 1) (r 2) i).mp checked
  simp only [e,r,i,Fin.lastCases_last,Fin.lastCases_castSucc] at tk head proof
  exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tg tn tk head hg
    (provable hM d reach tk proof)

private theorem conjunction_truth {w z F H P T X E R b x y n} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (tn : HenkinRebase.Typed (M := M) w z b n) (hd : HenkinBinary.Head (M := M) 0 w x y n) :
    (V).PairMember I b n T ↔ (V).PairMember I b x T ∧ (V).PairMember I b y T := by
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: x ::: y ::: n ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  let test := OriginalAxiomCodeTest.test false
  have omega := (ConstructibleParameters.omega_at _ v 0).mpr d.omega
  have A := (HenkinRebase.typed_at v 0 1 2 3).mpr tx
  have B := (HenkinRebase.typed_at v 0 1 2 4).mpr ty
  have N := (HenkinRebase.typed_at v 0 1 2 5).mpr tn
  have h := (HenkinBinary.head_at v 0 0 3 4 5).mpr hd
  constructor
  · intro hit
    have proj (right : Bool) := SourceInterpretation.read v (ForcingRelationGuardProof.project zf test right
      0 1 2 3 4 5 (.hyp omega) (.hyp d.zero) (.hyp A) (.hyp B) (.hyp N) (.hyp h))
    exact ⟨apply_checked hM d reach tn tx ((HenkinTrajectory.consequence_at v 0 1 2 5 3).mp (proj false)) hit,
      apply_checked hM d reach tn ty ((HenkinTrajectory.consequence_at v 0 1 2 5 4).mp (proj true)) hit⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨j,hj,tj⟩ := HenkinEquality.arrow hM d.omega ty tn
    obtain ⟨i,hi,ti⟩ := HenkinEquality.arrow hM d.omega tx tj
    let e := i ::: j ::: v
    have ax := InternalProofConjunction.conjunction_axiom (SourceInterpretation.zf hM e) test 2 3 4 5 6 7 1 0
      (.hyp ((ConstructibleParameters.omega_at _ e 2).mpr d.omega)) (.hyp d.zero)
      (.hyp ((HenkinRebase.typed_at e 2 3 4 5).mpr tx)) (.hyp ((HenkinRebase.typed_at e 2 3 4 6).mpr ty))
      (.hyp ((HenkinBinary.head_at e 0 2 5 6 7).mpr hd)) (.hyp ((HenkinBinary.head_at e 2 2 6 7 1).mpr hj))
      (.hyp ((HenkinBinary.head_at e 2 2 5 1 0).mpr hi))
    have yes := provable hM d reach ti ((HenkinAssignment.proven_at e 2 3 4 0).mp (SourceInterpretation.read e ax))
    have h₁ := HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tx tj ti hi hx yes
    exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory ty tn tj hj hy h₁

private theorem common_conjunction {w z F H P T X E R b x y} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (hx : (V).PairMember I b x T) (hy : (V).PairMember I b y T) :
    ∃ G, HenkinRebase.Typed (M := M) w z b G ∧ (V).PairMember I b G T ∧
      HenkinTrajectory.Consequence (M := M) w z b G x ∧ HenkinTrajectory.Consequence (M := M) w z b G y := by
  let v := w ::: z ::: b ::: x ::: y ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  have om : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)
  have l : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 3 1 2) := .hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr tx)
  have r : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 4 1 2) := .hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr ty)
  obtain ⟨G,_,head,typed⟩ := SourceInterpretation.read v (FormulaCodeConstruct.exists_of_fiber 2 5 0 (SyntaxAtomSyntax.two 3 4) 1 2
    (FormulaCodeConstructors.binary0 zf 0 1 2 3 4 om (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ l)) (.conjI l r))))
  let e : Fin 6 → (V).Domain := Fin.lastCases G v
  have tg := (HenkinRebase.typed_at e 0 1 2 5).mp typed
  have hd : HenkinBinary.Head (M := M) 0 w x y G := (HenkinBinary.head_at e 0 0 3 4 5).mp (by
    change Source.Formula.Realize (V).mem e (SyntaxNodeSyntax.constructor 2 5 (Fin.castSucc (0 : Fin 5))
      (SyntaxAtomSyntax.two (Fin.castSucc (3 : Fin 5)) (Fin.castSucc (4 : Fin 5))) (Fin.last 5))
    simpa only [SyntaxAtomSyntax.two_map] using head)
  have proj (side : Bool) := SourceInterpretation.read e (ForcingRelationGuardProof.project (SourceInterpretation.zf hM e)
    (OriginalAxiomCodeTest.test false) side 0 1 2 3 4 5 (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr d.omega))
    (.hyp d.zero) (.hyp ((HenkinRebase.typed_at e 0 1 2 3).mpr tx)) (.hyp ((HenkinRebase.typed_at e 0 1 2 4).mpr ty))
    (.hyp typed) (.hyp ((HenkinBinary.head_at e 0 0 3 4 5).mpr hd)))
  exact ⟨G,tg,(conjunction_truth hM d reach tx ty tg hd).mpr ⟨hx,hy⟩,
    (HenkinTrajectory.consequence_at e 0 1 2 5 3).mp (proj false),(HenkinTrajectory.consequence_at e 0 1 2 5 4).mp (proj true)⟩

include hM in
private theorem transitive_consequence {w z b A B C} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z)
    (ta : HenkinRebase.Typed (M := M) w z b A) (tb : HenkinRebase.Typed (M := M) w z b B) (tc : HenkinRebase.Typed (M := M) w z b C)
    (ab : HenkinTrajectory.Consequence (M := M) w z b A B) (bc : HenkinTrajectory.Consequence (M := M) w z b B C) :
    HenkinTrajectory.Consequence (M := M) w z b A C := by
  let v := w ::: z ::: b ::: A ::: B ::: C ::: Fin.elim0
  exact (HenkinTrajectory.consequence_at v 0 1 2 3 5).mp (SourceInterpretation.read v
    (ForcingRelationGuardProof.chain (SourceInterpretation.zf hM v) (OriginalAxiomCodeTest.test false) 0 1 2 3 4 5
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr ta))
      (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr tb)) (.hyp ((HenkinRebase.typed_at v 0 1 2 5).mpr tc))
      (.hyp ((HenkinTrajectory.consequence_at v 0 1 2 3 4).mpr ab)) (.hyp ((HenkinTrajectory.consequence_at v 0 1 2 4 5).mpr bc))))

private def guardIndices : Fin 10 → Fin 16 := 0 ::: 1 ::: 2 ::: 3 ::: 4 ::: 5 ::: 6 ::: 7 ::: 14 ::: 15 ::: Fin.elim0

private def finiteGuardFormula : Source.Formula 13 :=
  let test := OriginalAxiomCodeTest.test false
  .ex <| (FormulaCodeSyntax.formulaCode 0 13 1 5).conj <| (Source.SetLanguage.edge 8 5 13).conj <|
    (InternalProofBackground.implication test 0 1 5 13 10).conj <| (InternalProofBackground.implication test 0 1 5 13 11).conj <|
      .all <| (Source.Formula.mem 14 12).imp <| (Source.Formula.mem 14 9).imp <| .all <|
        (CheckerGuardColumns.nameFormula.rename guardIndices).imp (InternalProofBackground.implication test 0 1 5 13 15)

private def FiniteGuard (w z f j k b D S T width cond u n : (V).Domain) :=
  ∃ G, HenkinRebase.Typed (M := M) w z b G ∧ (V).PairMember I b G T ∧
    HenkinTrajectory.Consequence (M := M) w z b G cond ∧ HenkinTrajectory.Consequence (M := M) w z b G u ∧
    ∀ i, (V).mem i n → (V).mem i width → ∀ q, CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q →
      HenkinTrajectory.Consequence (M := M) w z b G q

private theorem finite_guard_at (v : Fin 13 → (V).Domain) :
    Source.Formula.Realize (V).mem v finiteGuardFormula ↔
      FiniteGuard hM (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) := by
  unfold finiteGuardFormula FiniteGuard
  apply exists_congr; intro G
  let e : Fin 14 → (V).Domain := Fin.lastCases G v
  refine and_congr (HenkinRebase.typed_at e 0 1 5 13) <| and_congr (KuratowskiZF.source_edge e 8 5 13) <|
    and_congr (HenkinTrajectory.consequence_at e 0 1 5 13 10) <| and_congr (HenkinTrajectory.consequence_at e 0 1 5 13 11) ?_
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  apply forall_congr'; intro q
  let a : Fin 16 → (V).Domain := Fin.lastCases q (Fin.lastCases (motive := fun _ => (V).Domain) i e)
  exact imp_congr ((DefinableMinimaChoice.realize_rename (V).mem CheckerGuardColumns.nameFormula guardIndices a).trans
    (CheckerGuardColumns.name_formula_at (a ∘ guardIndices))) (HenkinTrajectory.consequence_at a 0 1 5 13 15)

include hM in
private theorem separate_in_parent {n} (p : Source.Formula (n+1)) (v : Fin n → (V).Domain) (a : (V).Domain) :
    ∃ b, ∀ x, (V).mem x b ↔ (V).mem x a ∧ Source.Formula.Realize (V).mem (Fin.lastCases x v) p :=
  (GodelDefOutput.separation_semantics _ p).mp ((Translation.realizes_sentence M (Source.SetLanguage.separation p)).mp
    ((SeparationSyntax.source_separation p).semantically_entails M hM)) v a

attribute [local irreducible] finiteGuardFormula HenkinRebase.Typed HenkinTrajectory.Consequence CheckerGuardColumns.NameQuery in
/-- Combine the true name queries in the very same Henkin scope. Induction
uses the model's own omega, including its nonstandard assignment widths. -/
private theorem common_guard {w z F H P T X E R f j k b D S width cond u} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (aw : (V).mem width w)
    (tc : HenkinRebase.Typed (M := M) w z b cond) (hc : (V).PairMember I b cond T)
    (tu : HenkinRebase.Typed (M := M) w z b u) (hu : (V).PairMember I b u T)
    (names : ∀ i, (V).mem i width → ∀ q, CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q →
      HenkinRebase.Typed (M := M) w z b q ∧ (V).PairMember I b q T) :
    FiniteGuard hM w z f j k b D S T width cond u width := by
  classical
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  let zf := ModelTransfer.project_models_iff.mp hM
  let base : Fin 12 → (V).Domain := w ::: z ::: f ::: j ::: k ::: b ::: D ::: S ::: T ::: width ::: cond ::: u ::: Fin.elim0
  apply hw.induction (FiniteGuard hM w z f j k b D S T width cond u) _ _ _ width aw
  · obtain ⟨cut,reads⟩ := separate_in_parent hM finiteGuardFormula base w
    exact ⟨cut,fun n => (reads n).trans (and_congr Iff.rfl (finite_guard_at hM (Fin.lastCases n base)))⟩
  · intro empty he
    obtain ⟨G,tg,hg,gc,gu⟩ := common_conjunction hM d reach tc tu hc hu
    exact ⟨G,tg,hg,gc,gu,fun i hi => False.elim (he i hi)⟩
  · rintro i iw ⟨G,tg,hg,gc,gu,prior⟩ s next
    by_cases added : (V).mem i width ∧ ∃ q, CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q
    · obtain ⟨inside,q,hq⟩ := added
      obtain ⟨tq,trueq⟩ := names i inside q hq
      obtain ⟨A,ta,ha,ag,aq⟩ := common_conjunction hM d reach tg tq hg trueq
      have lift {y} (ty : HenkinRebase.Typed (M := M) w z b y) :=
        transitive_consequence hM d.omega d.zero ta tg ty ag
      refine ⟨A,ta,ha,lift tc gc,lift tu gu,?_⟩
      intro pos lt inWidth y query
      rcases (next pos).mp lt with earlier | eq
      · exact lift (names pos inWidth y query).1 (prior pos earlier inWidth y query)
      · obtain rfl := zf.1.eq_of_same_members pos i eq
        exact (CheckerGuardColumns.name_query_unique hM d.omega d.zero iw hq query) ▸ aq
    · refine ⟨G,tg,hg,gc,gu,?_⟩
      intro pos lt inWidth y query
      rcases (next pos).mp lt with earlier | eq
      · exact prior pos earlier inWidth y query
      · obtain rfl := zf.1.eq_of_same_members pos i eq
        exact False.elim (added ⟨inWidth,y,query⟩)

private theorem at_extensions {m} (k : Nat) (v : Fin m → (V).Domain) (p : Source.Formula (m+k))
    (all : ∀ e : Fin (m+k) → (V).Domain, (∀ i, e (HornBinderSyntax.old k i) = v i) → Source.Formula.Realize (V).mem e p) :
    Source.Formula.Realize (V).mem v (OriginalUniversalBlock.allMany k p) := by
  induction k with
  | zero => exact all v (fun _ => rfl)
  | succ k ih =>
    apply ih (.all p)
    intro e keep x
    apply all (Fin.lastCases x e)
    intro i
    exact (Fin.lastCases_castSucc ..).trans (keep i)

private def nameClause {m} (template : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41))
    (w z a f j k b D S G : Fin m) (x : Fin 8 → Fin m) : Source.Formula m :=
  (((Source.Formula.mem (x 0) a).conj (StructuralListFieldSyntax.field w D (x 0) (x 1))).conj
    ((PureQuotationSyntax.formula template w (x 2)).conj
      ((ForcingExistDomainImages.data 40 w f j z b S k (x 1) (x 3) (x 4) (x 5)).conj
        (SyntaxMixedFormulaJudgmentSyntax.substituted w (x 6) (x 5) z j z b (x 2) (x 7))))).imp
    (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G (x 7))

attribute [local irreducible] ForcingSourceDensity.compactSourceGuard ForcingPPLeaf.carrierAlignment ForcingSeparationConstructible.conditionMembershipAt ForcingExistDomainImages.data PureQuotationSyntax.formula InternalProofBackground.implication HenkinAxioms.Quoted HenkinAssignment.Mixed HenkinAssignment.Field CheckerGuardColumns.Projection StructuralListFieldSyntax.field SyntaxMixedFormulaJudgmentSyntax.substituted in
private theorem name_clause {m} (template : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41))
    (e : Fin m → (V).Domain) (w z a f j k b D S G : Fin m) (x : Fin 8 → Fin m)
    (names : ∀ i, (V).mem i (e a) → ∀ q, CheckerGuardColumns.queryFor (M := M) template (e w) (e z) (e f) (e j) (e k) (e b) (e D) (e S) i q →
      HenkinTrajectory.Consequence (M := M) (e w) (e z) (e b) (e G) q) :
    Source.Formula.Realize (V).mem e (nameClause template w z a f j k b D S G x) := by
  intro input
  have field := (HenkinAssignment.field_at e w D (x 0) (x 1)).mp input.1.2
  have quoted := (HenkinAxioms.quote_at e template w (x 2)).mp input.2.1
  have project := (CheckerGuardColumns.projection_at e w f j z b S k (x 1) (x 3) (x 4) (x 5)).mp input.2.2.1
  have mixed := (HenkinAssignment.mixed_at e w (x 6) (x 5) z j z b (x 2) (x 7)).mp input.2.2.2
  apply (HenkinTrajectory.consequence_at e w z b G (x 7)).mpr
  exact names (e (x 0)) input.1.1 (e (x 7)) ⟨e (x 1),e (x 2),e (x 3),e (x 4),e (x 5),e (x 6),field,quoted,project,mixed⟩

attribute [local irreducible] ForcingSourceDensity.compactSourceGuard ForcingPPLeaf.carrierAlignment ForcingSeparationConstructible.conditionMembershipAt ForcingExistDomainImages.data PureQuotationSyntax.formula InternalProofBackground.implication HenkinAxioms.Quoted HenkinAssignment.Mixed HenkinAssignment.Field CheckerGuardColumns.Projection StructuralListFieldSyntax.field SyntaxMixedFormulaJudgmentSyntax.substituted in
private theorem guard_at_columns {m} (v : Fin m → (V).Domain) (w z a f j k : Fin m) (env : Fin 4 → Fin m)
    (carrier : Source.Formula.Realize (V).mem v (ForcingSeparationConstructible.carrierGuard w z f j k (env 0) (env 2) (env 3)))
    (names : ∀ i, (V).mem i (v a) → ∀ q, CheckerGuardColumns.NameQuery (M := M) (v w) (v z) (v f) (v j) (v k)
        (v (env 0)) (v (env 1)) (v (env 2)) i q → HenkinTrajectory.Consequence (M := M) (v w) (v z) (v (env 0)) (v (env 3)) q) :
    Source.Formula.Realize (V).mem v ((ForcingSourceDensity.compactSourceGuard w z a f j k).rename (HornBinderSyntax.assign 4 env)) := by
  rw [ForcingSourceDensity.compactSourceGuard_at_columns w z a f j k env]
  refine ⟨carrier,?_⟩
  let r := @HornBinderSyntax.old m 8
  let template := ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain
  apply at_extensions (M := M) 8 v (nameClause template (r w) (r z) (r a) (r f) (r j) (r k) (r (env 0)) (r (env 1))
    (r (env 2)) (r (env 3)) (HornBinderSyntax.slot 8))
  intro e keep
  apply name_clause (M := M) template e
  simpa only [r,keep,template,CheckerGuardColumns.NameQuery] using names

attribute [local irreducible] ForcingSourceDensity.compactSourceGuard ForcingPPLeaf.carrierAlignment ForcingSeparationConstructible.conditionMembershipAt ForcingExistDomainImages.data PureQuotationSyntax.formula InternalProofBackground.implication HenkinAxioms.Quoted HenkinAssignment.Mixed HenkinAssignment.Field CheckerGuardColumns.Projection StructuralListFieldSyntax.field SyntaxMixedFormulaJudgmentSyntax.substituted in
private theorem guard_at_values {w z a f j k n physical relative b D S left right G}
    (aligned : CheckerGuardAssignment.Aligned (M := M) w f j k S)
    (condition : Source.Formula.Realize (V).mem (w ::: z ::: f ::: b ::: S ::: G ::: Fin.elim0)
      (ForcingSeparationConstructible.conditionMembershipAt 0 1 2 3 4 5))
    (names : ∀ i, (V).mem i a → ∀ q, CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q →
      HenkinTrajectory.Consequence (M := M) w z b G q) :
    let v := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: b ::: D ::: S ::: left ::: right ::: G ::: Fin.elim0
    let env : Fin 4 → Fin 15 := 9 ::: 10 ::: 11 ::: 14 ::: Fin.elim0
    Source.Formula.Realize (V).mem v ((ForcingSourceDensity.compactSourceGuard (0 : Fin 15) 1 2 3 4 5).rename (HornBinderSyntax.assign 4 env)) := by
  let v := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: b ::: D ::: S ::: left ::: right ::: G ::: Fin.elim0
  let env : Fin 4 → Fin 15 := 9 ::: 10 ::: 11 ::: 14 ::: Fin.elim0
  apply guard_at_columns (M := M) v 0 1 2 3 4 5 env _ names
  refine ⟨(CheckerGuardAssignment.aligned_at v 0 3 4 5 11).mpr aligned,?_⟩
  let ren : Fin 6 → Fin 15 := 0 ::: 1 ::: 3 ::: 9 ::: 11 ::: 14 ::: Fin.elim0
  have eq : (ForcingSeparationConstructible.conditionMembershipAt (0 : Fin 6) 1 2 3 4 5).rename ren =
      ForcingSeparationConstructible.conditionMembershipAt (0 : Fin 15) 1 3 9 11 14 :=
    (Source.Formula.conj.inj (ForcingSeparationConstructible.carrierGuard_rename (0 : Fin 6) 1 2 0 0 3 4 5 ren)).2
  change Source.Formula.Realize (V).mem v (ForcingSeparationConstructible.conditionMembershipAt 0 1 3 9 11 14)
  rw [← eq,DefinableMinimaChoice.realize_rename]
  have values : (v 0 ::: v 1 ::: v 3 ::: v 9 ::: v 11 ::: v 14 ::: Fin.elim0) =
      (w ::: z ::: f ::: b ::: S ::: G ::: Fin.elim0) := rfl
  simpa only [ren,map_cons,map_nil,values] using! condition

private theorem diagram_agreement {w z F H P T X E R a f j k n physical relative b D S left right}
    (d : Data hM w z F H P T X E R) (reach : Reached hM H b) (aw : (V).mem a w)
    (aligned : CheckerGuardAssignment.Aligned (M := M) w f j k S) (condition : CheckerGuardColumns.ConditionAt hM w z f b S T)
    (names : ∀ i, (V).mem i a → ∀ q, CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q →
      HenkinRebase.Typed (M := M) w z b q ∧ (V).PairMember I b q T)
    (tl : HenkinRebase.Typed (M := M) w z b left) (tr : HenkinRebase.Typed (M := M) w z b right)
    (comp : CheckerCompactSchema.AtQueries (M := M) w z a f j k n physical relative b D S left right) :
    (V).PairMember I b left T ↔ (V).PairMember I b right T := by
  obtain ⟨cond,tc,hc,applied⟩ := condition
  have common {u} (tu : HenkinRebase.Typed (M := M) w z b u) (hu : (V).PairMember I b u T) :
      ∃ G, HenkinRebase.Typed (M := M) w z b G ∧ (V).PairMember I b G T ∧
        (HenkinTrajectory.Consequence (M := M) w z b G left ↔ HenkinTrajectory.Consequence (M := M) w z b G right) ∧
        HenkinTrajectory.Consequence (M := M) w z b G u := by
    obtain ⟨G,tg,hg,gc,gu,allNames⟩ := common_guard hM d reach aw tc hc tu hu names
    exact ⟨G,tg,hg,comp G tg (guard_at_values aligned (applied G gc) (fun i hi => allNames i hi hi)),gu⟩
  constructor
  · intro h
    obtain ⟨G,tg,hg,law,gl⟩ := common tl h
    exact apply_checked hM d reach tg tr (law.mp gl) hg
  · intro h
    obtain ⟨G,tg,hg,law,gr⟩ := common tr h
    exact apply_checked hM d reach tg tl (law.mpr gr) hg

/-- Read the actual checked biconditional at a candidate as equality of
truth values in the diagram, retaining the arbitrary predicate operand. -/
theorem membership_equation {w z F H P T X E R b x y p both eqn} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (tp : HenkinRebase.Typed (M := M) w z b p) (tb : HenkinRebase.Typed (M := M) w z b both)
    (te : HenkinRebase.Typed (M := M) w z b eqn) (hb : HenkinBinary.Head (M := M) 0 w y p both)
    (he : HenkinBinary.Head (M := M) 3 w x both eqn) (hit : (V).PairMember I b eqn T) :
    (V).PairMember I b x T ↔ (V).PairMember I b y T ∧ (V).PairMember I b p T := by
  refine Iff.trans ?_ (conjunction_truth hM d reach ty tp tb hb)
  have dir (back : Bool) {A B} (ta : HenkinRebase.Typed (M := M) w z b A) (tc : HenkinRebase.Typed (M := M) w z b B)
      (ea : (if back then both else x) = A) (eb : (if back then x else both) = B) :
      (V).PairMember I b A T → (V).PairMember I b B T := by
    obtain ⟨i,hi,ti⟩ := HenkinEquality.arrow hM d.omega ta tc
    let v : Fin 7 → (V).Domain := w ::: z ::: b ::: x ::: both ::: eqn ::: i ::: Fin.elim0
    have arr : Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.binaryCode 2 0
        (if back then 4 else 3) (if back then 3 else 4) 6) := by
      cases back <;> subst A <;> subst B <;> exact (HenkinBinary.head_at v 2 ..).mpr hi
    have pr := ForcingCollectionPoint.biconditional_direction (SourceInterpretation.zf hM v) back 0 1 2 3 4 5 6
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)) (.hyp d.zero)
      (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr tx)) (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr tb))
      (.hyp ((HenkinBinary.head_at v 3 0 3 4 5).mpr he)) (.hyp arr)
    have arrow := apply_checked hM d reach te ti ((HenkinTrajectory.consequence_at v 0 1 2 5 6).mp (SourceInterpretation.read v pr)) hit
    exact fun h => HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory ta tc ti hi h arrow
  exact ⟨dir false tx tb rfl rfl,dir true tb tx rfl rfl⟩

open CheckerPointOpening

/-- The change of substitutions at a single named binder. The final mixed
table is the frame of the actual Henkin name at its new common scope. -/
def AtName (w z E b B rep value : (V).Domain) (before after : List (Operation (V).Domain)) :=
  (V).PairMember I rep value E ∧ ∃ lifted one mode R S term,
    lifts (M := M) w before lifted ∧ (V).SuccessorOf one z ∧
    NameTerm (M := M) w rep B term ∧ HenkinOpeningFrame.Frame (M := M) w mode z term one B z B R S ∧
    after = lifted ++ [.rebase one b B,.mixed R S one B z B]

/-- The closed query, its actual operand, and its named instance share the
same rebasing and instantiation witnesses in the original checker. -/
def NamedInstance (all_ : Bool) (w z b q B rep output : (V).Domain) :=
  CheckerNamedOpening.Instance hM all_ w z b q B rep output

private def prefixWidth (count : (V).Domain) : List (V).Domain → (V).Domain → Prop
  | .nil, a => a = count
  | .cons _ rest, A => ∃ a, prefixWidth count rest a ∧ (V).SuccessorOf A a

open CheckerNamedOpening (prefixNames)

def initialFields (w b : (V).Domain) (bound : Bool) :
    List (Operation (V).Domain) → (V).Domain → (V).Domain → Prop
  | [.mixed D S _ _ _ _] => CheckerNamedOpening.NamedField (M := M) w b (if bound then D else S)
  | _ => fun _ _ => False

abbrev SourceQuery (w z base : (V).Domain) (first : List (Operation (V).Domain)) (names : List (V).Domain)
    (a b raw q : (V).Domain) :=
  CheckerNamedOpening.Direct (M := M) w z a z b raw q (prefixNames (M := M) z (initialFields (M := M) w base true first) names)
    (initialFields (M := M) w base false first)

/-- A single substitution on the original code, with the named witnesses
in de Bruijn order followed by all names of the initial parameter table. -/
def Applied (w z base : (V).Domain) (first : List (Operation (V).Domain))
    (names : List (V).Domain) (b raw q : (V).Domain) :=
  ∃ count D nil a, first = [.mixed D nil count z z base] ∧ prefixWidth (M := M) count names a ∧
    CheckerNamedOpening.Direct (M := M) w z a z b raw q
      (prefixNames (M := M) z (CheckerNamedOpening.NamedField (M := M) w base D) names)
      (CheckerNamedOpening.NamedField (M := M) w base nil)

private theorem apply_binder (all_ : Bool) {w z base first names b raw q x stage rep out}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (head : HenkinExistential.Quantified (M := M) all_ w x raw)
    (query : Applied (M := M) w z base first names b raw q) (actual : NamedInstance hM all_ w z b q stage rep out) :
    Applied (M := M) w z base first (rep :: names) stage x out := by
  obtain ⟨count,D,nil,a,firstEq,width,run⟩ := query
  obtain ⟨A,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) a
  exact ⟨count,D,nil,A,firstEq,⟨a,width,su⟩,CheckerNamedOpening.binder hM all_ ow ez su head run actual⟩

include hM in
private theorem apply_binary (kind : Fin 4) {w z base first names b raw q l r X Y}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (src : HenkinBinary.Head (M := M) kind w l r raw)
    (dst : HenkinBinary.Head (M := M) kind w X Y q) (query : Applied (M := M) w z base first names b raw q) :
    Applied (M := M) w z base first names b l X ∧ Applied (M := M) w z base first names b r Y := by
  obtain ⟨count,D,nil,a,eq,width,run⟩ := query
  obtain ⟨left,right⟩ := CheckerNamedOpening.binary hM kind ow src dst run
  exact ⟨⟨count,D,nil,a,eq,width,left⟩,count,D,nil,a,eq,width,right⟩

include hM in
private theorem projected_query {m} (v : Fin m → (V).Domain) (w z ar pred scope guard body : Fin m)
    (x : Fin 11 → Fin m) (force : Bool) {base first child cond pair set prod b out}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (program : Source.Formula.Realize (V).mem v (ForcingSeparationPoint.FilterWitness.program w z ar pred scope guard body x))
    (shape : ∃ n D nil s, first = [.mixed D nil n (v z) (v z) base] ∧ (V).SuccessorOf s n ∧ (V).SuccessorOf (v ar) s)
    (query : Applied (M := M) (v w) (v z) base first [child,cond,pair,set,prod] b (v (x (if force then 3 else 2))) out) :
    SourceQuery (M := M) (v w) (v z) base first [child,cond,pair] (v scope) b (v (if force then body else guard)) out := by
  obtain ⟨count,D,nil,A,rfl,width,direct⟩ := query
  obtain ⟨n,_,_,s,eq,s₁,s₂⟩ := shape
  have countEq : count = n := by cases eq; rfl
  subst n
  obtain ⟨a₄,w₄,s₅⟩ := width
  obtain ⟨a₃,w₃,s₄⟩ := w₄
  obtain ⟨a₂,w₂,s₃⟩ := w₃
  obtain ⟨a₁,w₁,step₂⟩ := w₂
  obtain ⟨a₀,w₀,step₁⟩ := w₁
  change a₀ = count at w₀
  subst a₀
  have uniq {i j k : (V).Domain} (u : (V).SuccessorOf j i) (t : (V).SuccessorOf k i) : j = k :=
    (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun y => (u y).trans (t y).symm)
  have eq₁ := uniq step₁ s₁
  have eq₂ := uniq (eq₁ ▸ step₂) s₂
  have eq₃ := uniq (eq₂ ▸ s₃) ((HenkinRebase.succ_at hM v (x 4) ar).mp program.2.1)
  have eq₄ := uniq (eq₃ ▸ s₄) ((HenkinRebase.succ_at hM v (x 5) (x 4)).mp program.2.2.1)
  have eq₅ := uniq (eq₄ ▸ s₅) ((HenkinRebase.succ_at hM v (x 6) (x 5)).mp program.2.2.2.1)
  rw [eq₅] at direct
  exact CheckerFilterProjection.leaf hM v w z ar pred scope guard body x force ow program direct

private theorem close_exists {w z F H P T X E R b q B rep value out}
    (d : Data hM w z F H P T X E R) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (rb : Reached hM H b) (rs : Reached hM H B) (typed : HenkinRebase.Typed (M := M) w z b q)
    (eqr : (V).PairMember I rep value E) (instanceAt : NamedInstance hM false w z b q B rep out)
    (hit : (V).PairMember I B out T) : (V).PairMember I b q T := by
  obtain ⟨_,u,one,t,moved,su,head,name,reb,ins⟩ := instanceAt
  have tu := HenkinQuotientTruth.quantified_body_type hM false d.omega su head typed
  exact (iff_named hM d qf rb su tu typed head).mpr
    ⟨rep,B,t,moved,out,((d.equality rep value).mp eqr).1,rs,name,reb,ins,hit⟩

private theorem finish_opening (all_ : Bool) {w z F H P T X E R b q x u one rep value stage t moved out ops lifted}
    (d : Data hM w z F H P T X E R) (eqr : (V).PairMember I rep value E)
    (walk : CheckerPointOpening.run hM w lifted x u) (hl : lifts (M := M) w ops lifted)
    (su : (V).SuccessorOf one z) (head : HenkinExistential.Quantified (M := M) all_ w u q)
    (nt : NameTerm (M := M) w rep stage t) (rb : HenkinRebase.Rebased hM w one b u stage moved)
    (ins : Inst (M := M) w z stage one t moved out) :
    ∃ after, NamedInstance hM all_ w z b q stage rep out ∧ AtName hM w z E b stage rep value ops after ∧
      CheckerPointOpening.run hM w after x out := by
  obtain ⟨mode,L,S,frame,mix⟩ := HenkinOpeningFrame.root hM d.omega d.zero ins
  let tail : List (Operation (V).Domain) := [.rebase one b stage,.mixed L S one stage z stage]
  have last_ : CheckerPointOpening.run hM w tail u out := ⟨moved,rb,out,mix,rfl⟩
  exact ⟨lifted ++ tail,⟨HenkinMixedHeads.typed mix,u,one,t,moved,su,head,nt,rb,ins⟩,
    ⟨eqr,lifted,one,mode,L,S,t,hl,su,nt,frame,rfl⟩,run_append hM walk last_⟩

/-- Instantiate the actual binder at the prescribed element of the Henkin
quotient, whether or not the resulting instance belongs to its diagram. -/
private theorem open_at_element (all_ : Bool) {w z F H P T X E R K B b n q x value ops}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (reached : Reached hM H b) (head : HenkinExistential.Quantified (M := M) all_ w x n)
    (path : CheckerPointOpening.run hM w ops n q) (typed : HenkinRebase.Typed (M := M) w z b q) (hv : (V).mem value K) :
    ∃ stage out after, Reached hM H stage ∧ NamedInstance hM all_ w z b q stage value out ∧
      AtName hM w z E b stage value value ops after ∧ CheckerPointOpening.run hM w after x out := by
  obtain ⟨u,lifted,hu,hl,walk⟩ := CheckerPointOpening.quantified hM all_ d.omega d.zero head ops path
  obtain ⟨one,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) z
  have member := ((quot.names _).mp hv).1
  obtain ⟨stage,t,moved,out,rs,nt,rb,ins⟩ := HenkinQuotientTruth.open_at_name hM d reached su
    (HenkinQuotientTruth.quantified_body_type hM all_ d.omega su hu typed) member
  obtain ⟨after,checked,atName,rest⟩ := finish_opening hM all_ d (HenkinCongruence.refl hM d member) walk hl su hu nt rb ins
  exact ⟨stage,out,after,rs,checked,atName,rest⟩

private theorem open_binder (all_ : Bool) {w z F H P T X E R K B b n q x wanted}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rs : Reached hM H b)
    (head : HenkinExistential.Quantified (M := M) all_ w x n) (ops : List (Operation (V).Domain))
    (path : CheckerPointOpening.run hM w ops n q) (typed : HenkinRebase.Typed (M := M) w z b q)
    (hit : (V).PairMember I b q T) (provided : all_ = true → (V).mem wanted K) :
    ∃ value rep stage output childOps, (all_ = true → value = wanted) ∧ (V).mem value K ∧
      Reached hM H stage ∧ HenkinRebase.Typed (M := M) w z stage output ∧ (V).PairMember I stage output T ∧
      NamedInstance hM all_ w z b q stage rep output ∧
      AtName hM w z E b stage rep value ops childOps ∧ CheckerPointOpening.run hM w childOps x output := by
  obtain ⟨u,lifted,hu,hl,walk⟩ := CheckerPointOpening.quantified hM all_ d.omega d.zero head ops path
  obtain ⟨one,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) z
  have tu := HenkinQuotientTruth.quantified_body_type hM all_ d.omega su hu typed
  have choose : ∃ value rep stage term moved output, (all_ = true → value = wanted) ∧ (V).mem value K ∧
      (V).PairMember I rep value E ∧ Reached hM H stage ∧ NameTerm (M := M) w rep stage term ∧
      HenkinRebase.Rebased hM w one b u stage moved ∧ Inst (M := M) w z stage one term moved output ∧
      (V).PairMember I stage output T := by
    cases all_ with
    | true =>
      have hc := provided rfl
      obtain ⟨stage,t,moved,out,rs',eqr,nt,rb,ins,yes⟩ :=
        HenkinQuotientTruth.universal_at_element hM d quot qf rs su tu typed hu hit hc
      exact ⟨wanted,wanted,stage,t,moved,out,fun _ => rfl,hc,eqr,rs',nt,rb,ins,yes⟩
    | false =>
      obtain ⟨rep,stage,t,moved,out,hr,rs',nt,rb,ins,yes⟩ :=
        (iff_named hM d qf rs su tu typed hu).mp hit
      obtain ⟨value,hv,eqr,minimal⟩ := HenkinQuotient.minimum hM d hr
      exact ⟨value,rep,stage,t,moved,out,by simp,(quot.names value).mpr ⟨hv,minimal⟩,eqr,rs',nt,rb,ins,yes⟩
  obtain ⟨value,rep,stage,t,moved,out,fixed,hv,eqr,rs',nt,rb,ins,yes⟩ := choose
  obtain ⟨after,checked,atName,rest⟩ := finish_opening hM all_ d eqr walk hl su hu nt rb ins
  exact ⟨value,rep,stage,out,after,fixed,hv,rs',checked.1,yes,checked,atName,rest⟩

/-- Evaluate either physical binder over the coded Henkin ground. The child
is tested at the actual rebased name and its actual lifted substitution. -/
theorem physical_binder_value (all_ : Bool) {w z F H P T X E R K B b n q x}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rs : Reached hM H b)
    (head : HenkinExistential.Quantified (M := M) all_ w x n) (ops : List (Operation (V).Domain))
    (path : CheckerPointOpening.run hM w ops n q) (typed : HenkinRebase.Typed (M := M) w z b q)
    (test : (V).Domain → Prop)
    (child : ∀ value rep stage out after, (V).mem value K → Reached hM H stage →
      NamedInstance hM all_ w z b q stage rep out → AtName hM w z E b stage rep value ops after →
      CheckerPointOpening.run hM w after x out → ((V).PairMember I stage out T ↔ test value)) :
    (V).PairMember I b q T ↔ if all_ then (∀ value, (V).mem value K → test value)
      else ∃ value, (V).mem value K ∧ test value := by
  cases all_ with
  | false =>
    constructor
    · intro hit
      obtain ⟨value,rep,stage,out,after,_,hv,rB,_,yes,atInstance,atRep,rest⟩ :=
        open_binder hM false (wanted := z) d quot qf rs head ops path typed hit (by simp)
      exact ⟨value,hv,(child value rep stage out after hv rB atInstance atRep rest).mp yes⟩
    · rintro ⟨value,hv,yes⟩
      obtain ⟨stage,out,after,rB,atInstance,atRep,rest⟩ := open_at_element hM false d quot rs head path typed hv
      exact close_exists hM d qf rs rB typed atRep.1 atInstance ((child value value stage out after hv rB atInstance atRep rest).mpr yes)
  | true =>
    constructor
    · intro hit value hv
      obtain ⟨_,rep,stage,out,after,fixed,inside,rB,_,yes,atInstance,atRep,rest⟩ :=
        open_binder hM true (wanted := value) d quot qf rs head ops path typed hit (fun _ => hv)
      exact fixed rfl ▸ (child _ rep stage out after inside rB atInstance atRep rest).mp yes
    · intro every
      apply Classical.byContradiction
      intro miss
      obtain ⟨u,lifted,hu,hl,walk⟩ := CheckerPointOpening.quantified hM true d.omega d.zero head ops path
      obtain ⟨one,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) z
      have tu := HenkinQuotientTruth.quantified_body_type hM true d.omega su hu typed
      obtain ⟨rep,stage,t,moved,out,hr,rB,nt,rb,ins,no⟩ :=
        HenkinUniversalTruth.counterexample hM d qf rs su tu typed hu miss
      obtain ⟨value,hv,eqr,minimal⟩ := HenkinQuotient.minimum hM d hr
      have inK := (quot.names value).mpr ⟨hv,minimal⟩
      obtain ⟨after,atInstance,atRep,rest⟩ := finish_opening hM true d eqr walk hl su hu nt rb ins
      exact no ((child value rep stage out after inK rB atInstance atRep rest).mpr (every value inK))

/-- Evaluate the actual internal transformation NEG, including its occurrences
inside the compiled disjunction, implication and universal. -/
private theorem negative_shell {w z F H P T X E R K B ne width f j state poset order A forced raw nodes arrows}
    {g : GroundData (V).Domain}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (orderData : Poset hM g poset order) (aw : (V).mem width w)
    (nf : HenkinAssignment.Num (M := M) 42 f) (nj : HenkinAssignment.Num (M := M) 41 j) (sA : (V).SuccessorOf A width)
    (operands : CheckerNegativeForcing.Operands (M := M) ForcingTargetTheory.constructibleOrder w width A f j raw nodes)
    (shell : CheckerNegativeForcing.Shell (M := M) w forced nodes arrows) (truth : (V).Domain → Prop)
    (atChild : RawAt hM w z E H T g poset width f raw state truth) :
    RawAt hM w z E H T g poset width f forced state (fun p =>
      ∀ q, (V).mem q poset → (V).PairMember I q p order → ¬ truth q) := by
  intro p b D S out hp rs mix assigned right
  let parent : {u // (V).mem u K} := ⟨p,((pres.1 p).mp ((orderData.1 p).mp hp).1).1⟩
  let op : List (Operation (V).Domain) := [.mixed D S width f z b]
  have root : CheckerPointOpening.run hM w op forced out := ⟨out,mix,rfl⟩
  let test := fun q => (V).mem q poset → (V).PairMember I q p order → ¬ truth q
  have all := physical_binder_value hM true d quot qf rs shell.2.2.2.2 op root (HenkinMixedHeads.typed mix) test
  suffices opened : ∀ q rep stage result after, (V).mem q K → Reached hM H stage →
      NamedInstance hM true w z b out stage rep result → AtName hM w z E b stage rep q op after →
      CheckerPointOpening.run hM w after (arrows 3) result → ((V).PairMember I stage result T ↔ test q) by
    have allK : (V).PairMember I b out T ↔ ∀ q, (V).mem q K → test q := all opened
    exact allK.trans ⟨fun every q hq qp => every q ((pres.1 q).mp ((orderData.1 q).mp hq).1).1 hq qp,
      fun every q _ => every q⟩
  intro q rep stage result after hq rB inst atRep _
  let point : {u // (V).mem u K} := ⟨q,hq⟩
  have eqr := atRep.1
  obtain ⟨U,J,L,tname,Q,baseMix,cap,tNamed,body,oldBound,left,free⟩ :=
    CheckerNamedOpening.binder_tables hM true d.omega d.zero sA shell.2.2.2.2
    (CheckerNamedOpening.root mix) inst
  let ops : List (Operation (V).Domain) := [.mixed L J A f z stage]
  have path : CheckerPointOpening.run hM w ops (arrows 3) result := ⟨result,body,rfl⟩
  obtain ⟨m,o,_,⟨_,mr,rfl⟩,⟨_,orun,rfl⟩,⟨child,cr,rfl⟩,read⟩ :=
    CheckerNegativeForcing.at_opening hM d qf rB shell ops path inst.1
  have inside : (V).mem z A := by
    have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
    rcases (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).wellOrder.linear.compare z d.zero_mem width aw with he | lt | gt
    · exact (sA z).mpr (Or.inr he)
    · exact (sA z).mpr (Or.inl lt)
    · exact (d.zero _ gt).elim
  have nr := ((d.names rep).mp ((d.equality rep q).mp eqr).1).1
  obtain ⟨term,field,named⟩ := left z inside rep nr (Or.inl ⟨rfl,rfl⟩)
  have later := CheckerGuardAssignment.named_at_later_column hM d.omega nf right free
  let ps := CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok
  let vals := appendValue point (appendValue parent (appendValue (ps 33) ps))
  have same : (fun i : Fin 42 => (vals i.castSucc).val) = appendValue p (appendValue (g.params 33) g.params) := by
    funext i
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) i <;>
      simp only [vals,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
  have guards := CheckerNegativeForcing.guards hM (ne := ne) d quot qf rB ForcingTargetTheory.constructibleOrder nodes
    operands nf vals (same.symm ▸ later) inside field nr named eqr mr orun
  have stronger := (and_congr guards.1 guards.2).trans
    (CheckerGroundDecisions.forcing_guards hM zf pres ok orderData parent point hp)
  have tables := CheckerGuardColumns.mixed_columns baseMix
  have stageNat := (HenkinRebase.natural_fields hM inst.1).1
  have termTy := HenkinAtoms.name_typed hM d.omega d.zero_mem stageNat nr tNamed
  obtain ⟨new,namedNew,actualChild⟩ := CheckerNegativeForcing.rebound_child hM
    ForcingTargetTheory.constructibleOrder nodes operands d.omega d.zero nf nj tables.1 tables.2
    cap termTy nr tNamed eqr (appendValue (g.params 33) g.params) later cr
  have retained : CheckerBoundAssignment.Assigned hM w E width state (CheckerNamedOpening.NamedField (M := M) w stage U) := by
    intro i hi k ik v iv
    obtain ⟨c,cw,cv,named⟩ := assigned i hi k ik v iv
    have iw := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega).isOrdinal
      (ModelTransfer.project_models_iff.mp hM)
    exact ⟨c,cw,cv,oldBound k (HenkinIndex.bound hM d.omega (iw.transitive width aw i hi) ik) c cw named⟩
  have atQ (good : (V).mem q poset) := atChild q stage U new child good rB actualChild retained namedNew
  refine read.trans ⟨?_,?_⟩
  · intro accept good qp yes
    obtain ⟨hm,ho⟩ := stronger.mpr ⟨good,qp⟩
    exact accept hm ho ((atQ good).mpr yes)
  · intro veto hm ho hc
    obtain ⟨good,qp⟩ := stronger.mp ⟨hm,ho⟩
    exact veto good qp ((atQ good).mp hc)

/-- The original negative compiler and its strictly smaller child use the same
assignment. The new condition is substituted at slot 41, for every stronger
condition of the original order. -/
theorem physical_negation {w z F H P T X E R K B ne width f j n x state poset order}
    {g : GroundData (V).Domain}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (orderData : Poset hM g poset order) (aw : (V).mem width w) (nw : (V).mem n w)
    (nf : HenkinAssignment.Num (M := M) 42 f) (nj : HenkinAssignment.Num (M := M) 41 j)
    (head : CheckerQuotient.NegationHead (M := M) w x n) (truth : (V).Domain → Prop)
    (atChild : (V).mem x n → PhysicalAt hM w z E H T g poset width f j x state truth) :
    PhysicalAt hM w z E H T g poset width f j n state (fun p =>
      ∀ q, (V).mem q poset → (V).PairMember I q p order → ¬ truth q) := by
  intro p b forced D S out hp rs compiled mix assigned right
  obtain ⟨A,raw,nodes,arrows,sA,small,sub,operands,shell⟩ := CheckerNegativeForcing.from_checked hM
    ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain d.omega nw head compiled
  exact negative_shell hM d quot qf zf pres ok orderData aw nf nj sA operands shell truth
    ((physicalAt_raw hM).mp (atChild small) raw sub) p b D S out hp rs mix assigned right

private abbrev groundSlots : Ground 43 :=
  ⟨0,1,2,fun i => i.succ.succ.succ⟩

private abbrev groundEnv (g : GroundData (V).Domain) : Env V 43 :=
  ⟨g.carrier ::: g.relation ::: g.filter ::: g.params,fun _ => g.carrier⟩

/-- The Henkin ground and detecting quotients all come from the same countable
parent. The matrices use the model's own formula codes and assignment space. -/
structure ComparisonModel (s : PhysicalFrame (V).Domain) where
  falseCode : (V).Domain
  path : (V).Domain
  names : (V).Domain
  relation : (V).Domain
  parent : (V).Domain
  membership : (V).Domain
  nonempty : ∃ x, (V).mem x parent
  diagram : Data hM s.w s.z falseCode s.stages path s.truths names s.equality relation
  falsum : HenkinTrajectory.QuotedFalse (M := M) s.w falseCode
  quotient : HenkinQuotient.Presentation hM names s.equality relation parent membership
  parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM parent membership nonempty) nativeZF
  constructible : CodedConstructibleGround.Presentation hM parent membership s.ground.carrier s.ground.relation
  parameters : ∀ i, (V).mem (s.ground.params i) s.ground.carrier
  groundZF : FirstOrder.Theory.Models (codedGround hM s.ground ⟨s.ground.params 1,parameters 1⟩) nativeZF
  core : ForcingConcreteSystem.Core groundZF (groundParameters s.ground parameters)
  poset : Poset hM s.ground s.conditions s.order
  functions : (V).IsFunctionSpace I s.assignments s.w s.ground.carrier
  product : (V).IsCartesianProduct I s.pairs s.assignments s.conditions
  detects : ∀ p, (V).mem p s.conditions →
    ∃ q : CheckerRowDensity.GenericQuotient hM s.ground s.w s.conditions s.order s.assignments s.pairs, (V).mem p q.filter
  matrices : ∀ b n, HenkinRebase.Typed (M := M) s.w b s.z n →
    ∃ Y, CheckerQuotient.MatrixHistory hM s.ground s.w s.z b n s.assignments s.conditions s.order Y
  freeWidth : HenkinAssignment.Num (M := M) 42 s.free
  conditionSlot : HenkinAssignment.Num (M := M) 41 s.selected

private theorem ComparisonModel.regular {s} (c : ComparisonModel hM s) {width n Y}
    (hist : CheckerQuotient.MatrixHistory hM s.ground s.w s.z width n s.assignments s.conditions s.order Y) :
    CheckerRowDensity.Conditions hM s.conditions s.order s.assignments Y :=
  CheckerRowDensity.matrix hM (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => s.w) 0 c.diagram.omega)
    c.parameters c.groundZF c.core c.poset c.functions hist

private theorem ComparisonModel.at_condition {s} (c : ComparisonModel hM s) {width n Y state p}
    (typed : HenkinRebase.Typed (M := M) s.w width s.z n)
    (hist : CheckerQuotient.MatrixHistory hM s.ground s.w s.z width n s.assignments s.conditions s.order Y)
    (hf : (V).mem state s.assignments) (tail : Eventually I s.w state (s.ground.params 1))
    (hs : ∀ i a, (V).PairMember I i a state → isHS hM s.ground a) (hp : (V).mem p s.conditions) :
    (V).PairMember I state p Y ↔ CheckerRowDensity.AtCondition hM s.ground s.w s.z width n s.conditions s.order s.assignments s.pairs state p :=
  CheckerRowDensity.at_condition hM (groundEnv (M := M) s.ground) groundSlots c.diagram.omega c.diagram.zero typed hist
    (c.regular hM hist) c.detects c.functions c.product hf tail hs hp

private theorem width_mem {w b z n} (ty : HenkinRebase.Typed (M := M) w b z n) : (V).mem b w := by
  let v := w ::: b ::: z ::: n ::: Fin.elim0
  exact SourceInterpretation.read v (Source.Derives.conjL (.conjR (Internal.FormulaCodeProperties.guards
    0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr ty)))))

private theorem ComparisonModel.constant {s} (c : ComparisonModel hM s) {width n}
    (ty : HenkinRebase.Typed (M := M) s.w width s.z n) (bit : Bool)
    (head : HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant bit) s.w n) : PhysicalAgreement hM s width n := by
  intro Y row state hf tail hs p b raw D S out hp reach code query _ _
  obtain ⟨_,same⟩ := CheckerForcingConnectives.nullary hM _ _ bit c.diagram.omega ty head code query
  subst out
  have physical := CheckerForcingConnectives.constant_truth hM c.diagram c.falsum reach bit (HenkinMixedHeads.typed query) head
  refine physical.trans (Iff.trans ?_ (c.at_condition hM ty row hf tail hs hp).symm)
  constructor
  · intro yes q _ t ht _
    exact (constant_reading hM bit c.diagram.omega c.diagram.zero ty head q.model ((q.space t).mp ht)).mpr yes
  · intro valid
    obtain ⟨q,through⟩ := c.detects p hp
    obtain ⟨t,ht,rep⟩ := CheckerRowDensity.class_at_filter hM (groundEnv (M := M) s.ground) groundSlots q ((c.functions state).mp hf) hs
    exact (constant_reading hM bit c.diagram.omega c.diagram.zero ty head q.model ((q.space t).mp ht)).mp (valid q through t ht rep)

private theorem ComparisonModel.atom {s} (c : ComparisonModel hM s) {width n}
    (ty : HenkinRebase.Typed (M := M) s.w width s.z n) (eq : Bool) {x y}
    (head : CheckerAtomEvaluation.Head (M := M) eq s.w x y n) : PhysicalAgreement hM s width n := by
  intro Y row state hf _ _ p b raw D S out hp reach code query assigned free
  obtain ⟨inside,member⟩ := (c.poset.1 p).mp hp
  exact CheckerForcingAgreement.atom hM c.diagram c.quotient c.falsum reach c.parentZF c.constructible c.parameters row ty eq head
    ⟨p,inside⟩ hp member c.freeWidth code query (fun _ _ _ _ h => h) free hf ((c.functions state).mp hf) assigned

/-- A subexpression of the physical forcing code agrees with an actual
source instruction. Its ordinary reading is recorded in every coded model. -/
private def Matched (s : PhysicalFrame (V).Domain) (width raw : (V).Domain) (value : (V).Domain × (V).Domain → Prop) :=
  ∃ n, HenkinRebase.Typed (M := M) s.w width s.z n ∧ RawAgreement hM s width n raw ∧
    ∀ Q B code t, SetTheory.Internal.Smdl_d I code Q B → (V).IsSetFunctionFromTo I t s.w Q →
      (Read (M := M) true s.w s.z width s.z n code t ↔ value (code,t))

private theorem Matched.source {s width n raw} (ty : HenkinRebase.Typed (M := M) s.w width s.z n)
    (agree : RawAgreement hM s width n raw) : Matched hM s width raw
      (fun v => Read (M := M) true s.w s.z width s.z n v.1 v.2) :=
  ⟨n,ty,agree,fun _ _ _ _ _ _ => Iff.rfl⟩

private theorem ComparisonModel.recover {s} (c : ComparisonModel hM s) {width n raw value}
    (ty : HenkinRebase.Typed (M := M) s.w width s.z n) (matched : Matched hM s width raw value)
    (reading : ∀ Q B code t, SetTheory.Internal.Smdl_d I code Q B → (V).IsSetFunctionFromTo I t s.w Q →
      (Read (M := M) true s.w s.z width s.z n code t ↔ value (code,t))) : RawAgreement hM s width n raw := by
  obtain ⟨a,ta,agree,same⟩ := matched
  obtain ⟨X,child⟩ := c.matrices width a ta
  intro Y row state hf tail hs p b D S out hp reach query assigned free
  have atX := agree X child state hf tail hs p b D S out hp reach query assigned free
  refine atX.trans ((c.at_condition hM ta child hf tail hs hp).trans (Iff.trans ?_ (c.at_condition hM ty row hf tail hs hp).symm))
  constructor <;> intro holds q atP t ht rep
  · exact (reading _ _ _ _ q.model ((q.space t).mp ht)).mpr ((same _ _ _ _ q.model ((q.space t).mp ht)).mp (holds q atP t ht rep))
  · exact (same _ _ _ _ q.model ((q.space t).mp ht)).mpr ((reading _ _ _ _ q.model ((q.space t).mp ht)).mp (holds q atP t ht rep))

include hM in
private theorem checked_conjunction {w width z x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : HenkinRebase.Typed (M := M) w width z x) (ty : HenkinRebase.Typed (M := M) w width z y) :
    ∃ n, HenkinBinary.Head (M := M) 0 w x y n ∧ HenkinRebase.Typed (M := M) w width z n := by
  let v := w ::: width ::: z ::: x ::: y ::: Fin.elim0
  have left : Source.Derives (SourceInterpretation.valuation (V).mem v) (FormulaCodeSyntax.formulaCode 0 3 1 2) :=
    .hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr tx)
  obtain ⟨n,term⟩ := SourceInterpretation.read v (FormulaCodeConstructors.binary0 (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI (.conjR (FormulaCodeProperties.guards 0 3 1 2 left))
      (.conjI left (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr ty)))))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  exact ⟨n,(HenkinBinary.head_at e 0 0 3 4 5).mp term.1.2.1,(HenkinRebase.typed_at e 0 1 2 5).mp term.1.2.2⟩

include hM in
private theorem checked_negation {w width z x} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : HenkinRebase.Typed (M := M) w width z x) :
    ∃ n, CheckerQuotient.NegationHead (M := M) w x n ∧ HenkinRebase.Typed (M := M) w width z n := by
  let v := w ::: width ::: z ::: x ::: Fin.elim0
  have input : Source.Derives (SourceInterpretation.valuation (V).mem v) (FormulaCodeSyntax.formulaCode 0 3 1 2) :=
    .hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr tx)
  obtain ⟨n,term⟩ := SourceInterpretation.read v (FormulaCodeConstructors.negation (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI (.conjR (FormulaCodeProperties.guards 0 3 1 2 input)) input))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  exact ⟨n,(negation_at e 0 3 4).mp term.1.2.1,(HenkinRebase.typed_at e 0 1 2 4).mp term.1.2.2⟩

private theorem ComparisonModel.meet {s} (c : ComparisonModel hM s) {width x y raw l r}
    (head : HenkinBinary.Head (M := M) 0 s.w x y raw) (hl : Matched hM s width x l) (hr : Matched hM s width y r) :
    Matched hM s width raw (fun i => l i ∧ r i) := by
  obtain ⟨a,ta,atA,semA⟩ := hl
  obtain ⟨b,tb,atB,semB⟩ := hr
  obtain ⟨n,headN,tn⟩ := checked_conjunction hM c.diagram.omega ta tb
  refine ⟨n,tn,?_,fun Q B model t struc fn => (CheckerQuotient.binary_reading hM 0 c.diagram.omega c.diagram.zero tn headN struc fn).trans
    (and_congr (semA Q B model t struc fn) (semB Q B model t struc fn))⟩
  obtain ⟨L,left⟩ := c.matrices width a ta
  obtain ⟨R,right⟩ := c.matrices width b tb
  intro Y row state hf tail hs p stage D S out hp reach mix assigned free
  obtain ⟨first,second,shape,m₁,m₂⟩ := HenkinMixedHeads.binary_kind hM 0 c.diagram.omega head mix
  have read := conjunction_truth hM c.diagram reach (HenkinMixedHeads.typed m₁) (HenkinMixedHeads.typed m₂) (HenkinMixedHeads.typed mix) shape
  have vals := (and_congr (atA L left state hf tail hs p stage D S first hp reach m₁ assigned free)
    (atB R right state hf tail hs p stage D S second hp reach m₂ assigned free)).trans
    (and_congr (c.at_condition hM ta left hf tail hs hp) (c.at_condition hM tb right hf tail hs hp))
  exact read.trans (vals.trans ((CheckerRowDensity.conjunction_at_condition hM c.diagram.omega c.diagram.zero tn headN).symm.trans
    (c.at_condition hM tn row hf tail hs hp).symm))

private theorem ComparisonModel.negative {s} (c : ComparisonModel hM s) {width next x raw value}
    (su : (V).SuccessorOf next width)
    (code : CheckerForcingConnectives.NegativeOutput (M := M) ForcingTargetTheory.constructibleOrder s.w width next s.free s.selected x raw)
    (body : Matched hM s width x value) : Matched hM s width raw (fun i => ¬ value i) := by
  obtain ⟨a,ta,atA,sem⟩ := body
  obtain ⟨n,headN,tn⟩ := checked_negation hM c.diagram.omega ta
  refine ⟨n,tn,?_,fun Q B model t struc fn => (CheckerQuotient.negation_reading hM c.diagram.omega c.diagram.zero tn headN struc fn).trans
    (not_congr (sem Q B model t struc fn))⟩
  let v := s.w ::: width ::: next ::: s.free ::: s.selected ::: x ::: raw ::: Fin.elim0
  obtain ⟨nodes,arrows,ops,shape⟩ := CheckerNegativeForcing.decode (M := M) v ForcingTargetTheory.constructibleOrder 0 1 2 3 4 5 6 code
  obtain ⟨L,child⟩ := c.matrices width a ta
  intro Y row state hf tail hs p stage D S out hp reach mix assigned free
  have physical := negative_shell hM c.diagram c.quotient c.falsum c.parentZF c.constructible c.parameters c.poset
    (width_mem ta) c.freeWidth c.conditionSlot su ops shape (fun q => (V).PairMember I state q L)
    (atA L child state hf tail hs) p stage D S out hp reach mix assigned free
  exact physical.trans (CheckerRowDensity.negation_at_condition hM (groundEnv (M := M) s.ground) groundSlots
    c.diagram.omega c.diagram.zero tn ta headN row child (c.regular hM row) (c.regular hM child) c.detects
    c.functions c.product hf tail hs hp).symm

private theorem ComparisonModel.binary {s} (c : ComparisonModel hM s) {width n x y} (kind : Fin 4)
    (ty : HenkinRebase.Typed (M := M) s.w width s.z n) (head : HenkinBinary.Head (M := M) kind s.w x y n)
    (tx : HenkinRebase.Typed (M := M) s.w width s.z x) (ty' : HenkinRebase.Typed (M := M) s.w width s.z y)
    (left : PhysicalAgreement hM s width x) (right : PhysicalAgreement hM s width y) : PhysicalAgreement hM s width n := by
  apply PhysicalAgreement.of_raw hM
  intro raw code
  obtain ⟨_,_,next,L,R,su,runL,runR,shell⟩ := CheckerForcingConnectives.binary_codes hM kind _ _ c.diagram.omega
    (HenkinRebase.natural_fields hM ty).2 head code
  apply c.recover hM ty (CheckerForcingConnectives.fold_binary kind shell (Matched hM s width) _ _
    (Matched.source hM tx (left.raw hM runL)) (Matched.source hM ty' (right.raw hM runR))
    (fun _ _ _ _ _ => c.meet hM) (fun _ _ _ => c.negative hM su))
  intro Q B out t model fn
  exact CheckerQuotient.binary_reading hM kind c.diagram.omega c.diagram.zero ty head model fn

private theorem ComparisonModel.negation {s} (c : ComparisonModel hM s) {width n x}
    (ty : HenkinRebase.Typed (M := M) s.w width s.z n) (head : CheckerQuotient.NegationHead (M := M) s.w x n)
    (tx : HenkinRebase.Typed (M := M) s.w width s.z x) (smaller : PhysicalAgreement hM s width x) : PhysicalAgreement hM s width n := by
  obtain ⟨L,child⟩ := c.matrices width x tx
  intro Y row state hf tail hs p stage raw D S out hp reach code mix assigned free
  have physical := physical_negation hM c.diagram c.quotient c.falsum c.parentZF c.constructible c.parameters c.poset
    (width_mem ty) (HenkinRebase.natural_fields hM ty).2 c.freeWidth c.conditionSlot head (fun q => (V).PairMember I state q L)
    (fun _ => smaller L child state hf tail hs) p stage raw D S out hp reach code mix assigned free
  exact physical.trans (CheckerRowDensity.negation_at_condition hM (groundEnv (M := M) s.ground) groundSlots c.diagram.omega
    c.diagram.zero ty tx head row child (c.regular hM row) (c.regular hM child) c.detects c.functions c.product hf tail hs hp).symm

private def GroundQuery (s : PhysicalFrame (V).Domain) (a raw p b out : (V).Domain)
    (names : (V).Domain → (V).Domain → Prop) :=
  ∃ D S, HenkinAssignment.Mixed (M := M) s.w D S a s.free s.z b raw out ∧ CheckerNamedOpening.Column (M := M) s.w a b D names ∧
    CheckerGuardTruth.NamedTable hM s.w s.equality b S (appendValue p (appendValue (s.ground.params 33) s.ground.params))

private theorem ComparisonModel.binder_value {s} (c : ComparisonModel hM s) {a A raw child p b out names} (all_ : Bool)
    (reach : Reached hM s.stages b) (succ : (V).SuccessorOf A a) (head : HenkinExistential.Quantified (M := M) all_ s.w child raw)
    (q : GroundQuery hM s a raw p b out names) (test : (V).Domain → Prop)
    (evaluate : ∀ x rep stage result, (V).mem x c.parent → (V).mem rep s.w → (V).PairMember I rep x s.equality →
      Reached hM s.stages stage → GroundQuery hM s A child p stage result (CheckerNamedOpening.push (M := M) s.z rep names) →
        ((V).PairMember I stage result s.truths ↔ test x)) :
    (V).PairMember I b out s.truths ↔ if all_ then ∀ x, (V).mem x c.parent → test x else ∃ x, (V).mem x c.parent ∧ test x := by
  obtain ⟨D,S,mix,col,named⟩ := q
  let ops : List (Operation (V).Domain) := [.mixed D S a s.free s.z b]
  have path : CheckerPointOpening.run hM s.w ops raw out := ⟨out,mix,rfl⟩
  refine physical_binder_value hM all_ c.diagram c.quotient c.falsum reach head ops path (HenkinMixedHeads.typed mix) test ?_
  intro x rep stage result _ inside later inst atName _
  have eqr := atName.1
  have nat := ((c.diagram.names rep).mp ((c.diagram.equality rep x).mp eqr).1).1
  have exactQ : CheckerNamedOpening.Direct (M := M) s.w s.z a s.free b raw out names (CheckerNamedOpening.NamedField (M := M) s.w b S) :=
    ⟨D,S,mix,col,fun _ _ _ _ h => h⟩
  obtain ⟨_,J,L,_,_,_,_,_,actual,_,bc,fc⟩ := CheckerNamedOpening.binder_tables hM all_ c.diagram.omega c.diagram.zero succ head exactQ inst
  exact evaluate x rep stage result inside nat eqr later ⟨L,J,actual,bc,CheckerGuardAssignment.named_at_later_column hM c.diagram.omega c.freeWidth named fc⟩

private theorem ComparisonModel.split_query {s} (c : ComparisonModel hM s) {a raw x y p b out names}
    (arrow : Bool) (reach : Reached hM s.stages b) (head : HenkinBinary.Head (M := M) (if arrow then 2 else 0) s.w x y raw)
    (q : GroundQuery hM s a raw p b out names) :
    ∃ u v, GroundQuery hM s a x p b u names ∧ GroundQuery hM s a y p b v names ∧
      ((V).PairMember I b out s.truths ↔ if arrow then ((V).PairMember I b u s.truths → (V).PairMember I b v s.truths)
        else (V).PairMember I b u s.truths ∧ (V).PairMember I b v s.truths) := by
  obtain ⟨D,S,mix,col,named⟩ := q
  obtain ⟨u,v,shape,mx,my⟩ := HenkinMixedHeads.binary_kind hM _ c.diagram.omega head mix
  refine ⟨u,v,⟨D,S,mx,col,named⟩,⟨D,S,my,col,named⟩,?_⟩
  cases arrow with
  | false => exact conjunction_truth hM c.diagram reach (HenkinMixedHeads.typed mx) (HenkinMixedHeads.typed my) (HenkinMixedHeads.typed mix) shape
  | true =>
    exact HenkinImplicationTruth.iff_imp hM c.diagram c.falsum reach
      (HenkinMixedHeads.typed mx) (HenkinMixedHeads.typed my) (HenkinMixedHeads.typed mix) shape

private abbrev ComparisonModel.parentValues {s} (c : ComparisonModel hM s) (p x : {u // (V).mem u c.parent}) :=
  let ps := CodedConstructibleGround.inParent hM c.constructible ∘ groundParameters s.ground c.parameters
  appendValue x (appendValue p (appendValue (ps 33) ps))

private theorem ComparisonModel.guard_value {s} (c : ComparisonModel hM s) {a A zHead raw b out rep names}
    (bit : Bool) (order : Source.Formula 42) (p x : {u // (V).mem u c.parent}) (reach : Reached hM s.stages b)
    (aw : (V).mem a s.w) (su : (V).SuccessorOf A a) (zero : HenkinAtoms.VariableCode (M := M) true s.w s.z zHead)
    (cw : (V).mem rep s.w) (eqr : (V).PairMember I rep x.val s.equality)
    (code : CheckerQuantifiedForcing.Guard (M := M) bit order s.w A s.free zHead raw)
    (query : GroundQuery hM s A raw p.val b out (CheckerNamedOpening.push (M := M) s.z rep names)) :
    (V).PairMember I b out s.truths ↔ Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM c.parent c.membership c.nonempty)).mem (c.parentValues hM p x)
        (ForcingGuardCode.sourceTemplate bit order) := by
  obtain ⟨D,S,mixed,col,free⟩ := query
  have iz := CheckerNamedOpening.zero_below hM c.diagram.omega c.diagram.zero aw su
  obtain ⟨t,field,nt⟩ := col s.z iz rep cw (Or.inl ⟨rfl,rfl⟩)
  let values := c.parentValues hM p x
  have same : (fun i : Fin 42 => (values i.castSucc).val) = appendValue p.val (appendValue (s.ground.params 33) s.ground.params) := by
    funext i
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun j => ?_) k) i <;>
      simp only [values,ComparisonModel.parentValues,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
  exact CheckerQuantifiedForcing.read_guard hM (ne := c.nonempty) bit order c.diagram c.quotient c.falsum reach c.freeWidth values
    (same.symm ▸ free) zero iz field cw nt eqr code mixed

private theorem ComparisonModel.inner_order {s} (c : ComparisonModel hM s) {a A B ref reverse raw p q r b out qRep rRep names}
    (reach : Reached hM s.stages b) (aw : (V).mem a s.w) (an : (V).mem A s.w)
    (sA : (V).SuccessorOf A a) (sB : (V).SuccessorOf B A)
    (hq : (V).mem q s.conditions) (hr : (V).mem r s.conditions)
    (nq : (V).mem qRep s.w) (nr : (V).mem rRep s.w) (eqQ : (V).PairMember I qRep q s.equality) (eqR : (V).PairMember I rRep r s.equality)
    (zero : HenkinAtoms.VariableCode (M := M) true s.w s.z ref)
    (guard : CheckerQuantifiedForcing.Guard (M := M) true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)
      s.w A s.free ref reverse) (rebound : CheckerQuantifiedForcing.Rebind (M := M) s.w A s.free B s.selected reverse raw)
    (query : GroundQuery hM s B raw p b out
      (CheckerNamedOpening.push (M := M) s.z rRep (CheckerNamedOpening.push (M := M) s.z qRep names))) :
    (V).PairMember I b out s.truths ↔ (V).PairMember I r q s.order := by
  obtain ⟨D,S,mixed,col,free⟩ := query
  obtain ⟨bd,fr⟩ := CheckerGuardColumns.mixed_columns mixed
  obtain ⟨t,L,_,_,cons,typed,nt,base,rest⟩ := CheckerNamedOpening.split_column hM c.diagram.omega c.diagram.zero an sB nr bd col
  obtain ⟨J,update,named⟩ := CheckerQuantifiedForcing.replacement hM c.diagram.omega c.freeWidth c.conditionSlot fr typed nr nt eqR
    (appendValue (s.ground.params 33) s.ground.params) free
  have read := CheckerQuantifiedForcing.at_rebind hM c.diagram.omega c.diagram.zero typed cons base update rebound mixed
  let v := (⟨r,((c.constructible.1 r).mp ((c.poset.1 r).mp hr).1).1⟩ : {u // (V).mem u c.parent})
  let u := (⟨q,((c.constructible.1 q).mp ((c.poset.1 q).mp hq).1).1⟩ : {u // (V).mem u c.parent})
  exact (c.guard_value hM true _ v u reach aw sA zero nq eqQ guard ⟨L,J,read,rest,named⟩).trans
    (CheckerGroundDecisions.rebound_order hM c.parentZF c.constructible c.parameters c.poset u v hq hr)

private theorem ComparisonModel.open_child {s} (c : ComparisonModel hM s) {a A B C raw body p r stage out rRep qRep xRep names}
    (aw : (V).mem a s.w) (an : (V).mem A s.w) (bn : (V).mem B s.w)
    (sA : (V).SuccessorOf A a) (sB : (V).SuccessorOf B A) (sC : (V).SuccessorOf C B)
    (nq : (V).mem qRep s.w) (nr : (V).mem rRep s.w) (nx : (V).mem xRep s.w) (eqR : (V).PairMember I rRep r s.equality)
    (emit : CheckerQuantifiedForcing.Child (M := M) s.w a A B C s.free s.selected raw body)
    (query : GroundQuery hM s C body p stage out (CheckerNamedOpening.push (M := M) s.z xRep
      (CheckerNamedOpening.push (M := M) s.z rRep (CheckerNamedOpening.push (M := M) s.z qRep names)))) :
    GroundQuery hM s A raw r stage out (CheckerNamedOpening.push (M := M) s.z xRep names) := by
  obtain ⟨Dx,S,mixed,col,free⟩ := query
  obtain ⟨table,tableS⟩ := CheckerGuardColumns.mixed_columns mixed
  obtain ⟨x,Dr,xw,_,cx,tx,nameX,restR,colR⟩ := CheckerNamedOpening.split_column hM c.diagram.omega c.diagram.zero bn sC nx table col
  obtain ⟨rName,Dq,_,_,cr,tr,nameR,restQ,colQ⟩ := CheckerNamedOpening.split_column hM c.diagram.omega c.diagram.zero an sB nr restR colR
  obtain ⟨q,base,qw,baseNat,cq,_,_,baseTable,cols⟩ := CheckerNamedOpening.split_column hM c.diagram.omega c.diagram.zero aw sA nq restQ colQ
  obtain ⟨J,update,right⟩ := CheckerQuantifiedForcing.replacement hM c.diagram.omega c.freeWidth c.conditionSlot tableS tr nr nameR eqR
    (appendValue (s.ground.params 33) s.ground.params) free
  let u := s.w ::: x ::: base ::: Fin.elim0
  obtain ⟨D,_,built⟩ := SourceInterpretation.read u (StructuralConsCore.exists_cons (SourceInterpretation.zf hM u) 0 1 2
    (.hyp ((ConstructibleParameters.omega_at _ u 0).mpr c.diagram.omega)) (.hyp xw) (.hyp baseNat))
  let ext := Fin.lastCases (motive := fun _ => (V).Domain) D u
  have cd := (CheckerNamedOpening.cons_at ext 0 1 2 3).mp built
  obtain ⟨one,unit⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) s.z
  obtain ⟨_,prior,_,_,_,coordinate⟩ := free (41 : Fin 42)
  have atCondition := coordinate s.selected c.conditionSlot
  let v := s.w ::: s.z ::: a ::: A ::: B ::: C ::: s.free ::: s.selected ::: stage ::: one ::: base ::: Dq ::: Dr ::: Dx ::: D :::
    S ::: J ::: q ::: rName ::: x ::: prior ::: raw ::: body ::: out ::: Fin.elim0
  let obj := SourceInterpretation.zf hM v
  have ow : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr c.diagram.omega)
  have nj : Source.Derives (SourceInterpretation.valuation (V).mem v) (SyntaxNumeralSyntax.numeral 41 7) :=
    .hyp ((HenkinAssignment.num_at v 41 7).mpr c.conditionSlot)
  have env := ForcingSourceDensity.existential_child_at_named_columns obj 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
    ow (.hyp c.diagram.zero) (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr sA)) (.hyp ((HenkinRebase.succ_at hM v 9 1).mpr unit))
    (SyntaxNumerals.range obj 41 0 7 ow nj) (SyntaxNumerals.less obj 41 42 (by decide) 7 6 nj (.hyp ((HenkinAssignment.num_at v 42 6).mpr c.freeWidth)))
    (.hyp ((HenkinAssignment.table_at v 0 2 1 8 10).mpr baseTable)) (.hyp ((HenkinAssignment.table_at v 0 6 1 8 15).mpr tableS)) (.hyp qw)
    (.hyp ((HenkinAtoms.term_at v 0 1 8 18).mpr tr)) (.hyp ((HenkinAtoms.term_at v 0 1 8 19).mpr tx))
    (.hyp ((CheckerNamedOpening.cons_at v 0 17 10 11).mpr cq)) (.hyp ((CheckerNamedOpening.cons_at v 0 18 11 12).mpr cr))
    (.hyp ((CheckerNamedOpening.cons_at v 0 19 12 13).mpr cx)) (.hyp ((CheckerNamedOpening.cons_at v 0 19 10 14).mpr cd))
    (.hyp ((HenkinAssignment.field_at v 0 15 7 20).mpr atCondition)) (.hyp ((CheckerNegativeForcing.replaced_at v 0 6 1 8 15 7 18 16).mpr update))
    (.hyp ((CheckerQuantifiedForcing.child_at v 0 2 3 4 5 6 7 21 22).mpr emit)) (.hyp ((HenkinAssignment.mixed_at v 0 13 15 5 6 1 8 22 23).mpr mixed))
  exact ⟨D,J,(HenkinAssignment.mixed_at v 0 14 16 3 6 1 8 21 23).mp (SourceInterpretation.read v env),
    CheckerNamedOpening.column_cons hM c.diagram.omega c.diagram.zero aw sA xw baseNat cd nameX cols,right⟩

include hM in
private theorem succ_in_omega {w a A} (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (su : (V).SuccessorOf A a) : (V).mem A w := by
  let v := w ::: a ::: A ::: Fin.elim0
  exact SourceInterpretation.read v (OmegaStructureAlgebra.successor_member 0 2 1 (ZFContext.arithmetic (SourceInterpretation.zf hM v)).base.extensionality
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr su)))

/-- Evaluate the three actual binders in the parent diagram. The r that
witnesses density is written into the condition slot of the same child
program, and x is written into the successor assignment. -/
private theorem ComparisonModel.existential_row {s} (c : ComparisonModel hM s) {a A B C raw forced n x}
    (sA : (V).SuccessorOf A a) (sB : (V).SuccessorOf B A) (sC : (V).SuccessorOf C B)
    (code : CheckerQuantifiedForcing.Output (M := M) false ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      s.w a A B C s.free s.selected raw forced)
    (ty : HenkinRebase.Typed (M := M) s.w a s.z n) (head : HenkinExistential.Head (M := M) s.w x n)
    (tx : HenkinRebase.Typed (M := M) s.w A s.z x) (body : RawAgreement hM s A x raw) : RawAgreement hM s a n forced := by
  obtain ⟨plan⟩ := CheckerQuantifiedForcing.decode hM c.diagram.zero code
  obtain ⟨X,child⟩ := c.matrices A x tx
  have aw := width_mem ty
  have an := width_mem tx
  have bn := succ_in_omega hM c.diagram.omega an sB
  let model := ModelTransfer.project_models_iff.mp hM
  let ow := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => s.w) 0 c.diagram.omega
  intro Y hist state hf tail hs p b D S out hp reach mixed assigned free
  let names := CheckerNamedOpening.NamedField (M := M) s.w b D
  let push := CheckerNamedOpening.push (M := M) s.z
  let cond (v : (V).Domain) (inP : (V).mem v s.conditions) : {v // (V).mem v c.parent} :=
    ⟨v,((c.constructible.1 v).mp ((c.poset.1 v).mp inP).1).1⟩
  let hit := fun r x => ∃ u, SetTheory.Internal.Senv_update_d I state a x u ∧ (V).PairMember I u r X
  let eligible := fun x => (V).mem x s.ground.carrier ∧ isHS hM s.ground x
  let witness := fun r => ∃ x, (V).mem x s.ground.carrier ∧ isHS hM s.ground x ∧ hit r x
  have nameCase {qr rr r stage exName} (nq : (V).mem qr s.w) (nr : (V).mem rr s.w) (eqR : (V).PairMember I rr r s.equality) (hr : (V).mem r s.conditions)
      (stageAt : Reached hM s.stages stage) (query : GroundQuery hM s B (plan.spine 1) p stage exName (push rr (push qr names))) :
      (V).PairMember I stage exName s.truths ↔ witness r := by
    have openName := c.binder_value hM false stageAt sC plan.head1 query (fun x => eligible x ∧ hit r x)
    suffices physical : (V).PairMember I stage exName s.truths ↔ ∃ x, (V).mem x c.parent ∧ eligible x ∧ hit r x by
      exact physical.trans ⟨fun ⟨x,_,⟨inside,sym⟩,read⟩ => ⟨x,inside,sym,read⟩,
        fun ⟨x,inside,sym,read⟩ => ⟨x,((c.constructible.1 x).mp inside).1,⟨inside,sym⟩,read⟩⟩
    apply openName
    intro value name stage result inK nw eqr onStage after
    obtain ⟨domCode,childCode,domain,under,both⟩ := c.split_query hM false onStage plan.head0 after
    let point : {y // (V).mem y c.parent} := ⟨value,inK⟩
    have test := (c.guard_value hM true _ (cond p hp) point onStage bn sC plan.top nw eqr plan.domain domain).trans
      (CheckerForcingAgreement.name_guard hM c.parentZF c.constructible c.parameters c.groundZF c.core point (cond p hp))
    refine both.trans ((and_congr test Iff.rfl).trans (and_congr_right fun good => ?_))
    obtain ⟨col,table,run,bound,named⟩ := c.open_child hM aw an bn sA sB sC nq nr nw eqR plan.child under
    obtain ⟨u,update,fn⟩ := SetTheory.Internal.senv_update_exists_l I model ((c.functions state).mp hf) aw good.1
    have keep : ∀ i v, (V).PairMember I i v u → isHS hM s.ground v := by
      intro i v edge
      rcases (update.2 i v).mp edge with ⟨_,rfl⟩ | ⟨_,old⟩
      · exact good.2
      · exact hs i v old
    have parent := CheckerBoundAssignment.extend hM c.diagram.omega c.diagram.zero aw sA nw eqr assigned update
    have rawAt := body X child u ((c.functions u).mpr fn) (eventually_update I model ow aw tail update) keep
    have atNew := rawAt r stage col table childCode hr onStage run (parent.to_column hM c.diagram.omega an bound) named
    refine atNew.trans ⟨fun yes => ⟨u,update,yes⟩,?_⟩
    rintro ⟨v,uv,yes⟩
    exact (SetTheory.Internal.senv_update_unique_l I (ModelTransfer.extensionality hM) uv update) ▸ yes
  have rCase {q qr stage rExists} (nq : (V).mem qr s.w) (eqQ : (V).PairMember I qr q s.equality)
      (hq : (V).mem q s.conditions) (onStage : Reached hM s.stages stage)
      (query : GroundQuery hM s A (plan.spine 4) p stage rExists (push qr names)) :
      (V).PairMember I stage rExists s.truths ↔ ∃ r, (V).mem r s.conditions ∧ (V).PairMember I r q s.order ∧ witness r := by
    have atBinder := c.binder_value hM false onStage sB plan.head4 query
      (fun r => (V).mem r s.conditions ∧ (V).PairMember I r q s.order ∧ witness r)
    suffices checked : (V).PairMember I stage rExists s.truths ↔ ∃ r, (V).mem r c.parent ∧
        (V).mem r s.conditions ∧ (V).PairMember I r q s.order ∧ witness r by
      exact checked.trans ⟨fun ⟨r,_,fields⟩ => ⟨r,fields⟩,fun ⟨r,hr,rest⟩ => ⟨r,(cond r hr).property,hr,rest⟩⟩
    apply atBinder
    intro r rr st result inK nr eqR later atR
    let point : {y // (V).mem y c.parent} := ⟨r,inK⟩
    obtain ⟨memCode,rest,qMem,qRest,first⟩ := c.split_query hM false later plan.head3 atR
    obtain ⟨ordCode,exName,qOrd,qName,second⟩ := c.split_query hM false later plan.head2 qRest
    have mem := (c.guard_value hM false _ (cond p hp) point later an sB plan.top nr eqR plan.rMember qMem).trans
      (CheckerGroundDecisions.conditions hM c.parentZF c.constructible c.parameters c.poset point).symm
    refine first.trans ((and_congr mem second).trans (and_congr_right fun hr => ?_))
    exact and_congr (c.inner_order hM later aw an sA sB hq hr nq nr eqQ eqR plan.qTop plan.reversedOrder plan.rOrder qOrd)
      (nameCase nq nr eqR hr later qName)
  let root : GroundQuery hM s a forced p b out names := ⟨D,S,mixed,fun _ _ _ _ h => h,free⟩
  have outer := c.binder_value hM true reach sA plan.head7 root
    (fun q => (V).mem q s.conditions → (V).PairMember I q p s.order → ∃ r, (V).mem r s.conditions ∧ (V).PairMember I r q s.order ∧ witness r)
  have physical : (V).PairMember I b out s.truths ↔ ∀ q, (V).mem q c.parent → (V).mem q s.conditions →
      (V).PairMember I q p s.order → ∃ r, (V).mem r s.conditions ∧ (V).PairMember I r q s.order ∧ witness r := by
    apply outer
    intro q qr stage result inK nq eqQ later atQ
    let point : {v // (V).mem v c.parent} := ⟨q,inK⟩
    obtain ⟨memCode,rest,qMem,qRest,first⟩ := c.split_query hM true later plan.head6 atQ
    obtain ⟨ordCode,exCode,qOrd,qEx,second⟩ := c.split_query hM true later plan.head5 qRest
    have tests := (and_congr (c.guard_value hM false _ (cond p hp) point later aw sA plan.top nq eqQ plan.qMember qMem)
      (c.guard_value hM true _ (cond p hp) point later aw sA plan.top nq eqQ plan.qOrder qOrd)).trans
      (CheckerGroundDecisions.forcing_guards hM c.parentZF c.constructible c.parameters c.poset (cond p hp) point hp)
    constructor
    · intro yes hq qp
      obtain ⟨m,o⟩ := tests.mpr ⟨hq,qp⟩
      exact (rCase nq eqQ hq later qEx).mp (second.mp (first.mp yes m) o)
    · intro every
      apply first.mpr
      intro m
      apply second.mpr
      intro o
      obtain ⟨hq,qp⟩ := tests.mp ⟨m,o⟩
      exact (rCase nq eqQ hq later qEx).mpr (every hq qp)
  have row := CheckerRowDensity.existential_at_condition hM (groundEnv (M := M) s.ground) groundSlots c.diagram.omega c.diagram.zero
    ty sA head hist child (c.regular hM hist) (c.regular hM child) c.detects c.functions c.product hf tail hs hp
  exact physical.trans (Iff.trans ⟨fun every q hq => every q (cond q hq).property hq,fun every q _ => every q⟩ row.symm)

/-- The universal instruction of the original compiler is the negative
of an existential with negative matrix. Both intermediate matrices are
actual codes in the ground model's omega. -/
private theorem ComparisonModel.binder {s} (c : ComparisonModel hM s) {a A n x} (all_ : Bool)
    (ty : HenkinRebase.Typed (M := M) s.w a s.z n) (head : HenkinExistential.Quantified (M := M) all_ s.w x n)
    (sA : (V).SuccessorOf A a) (tx : HenkinRebase.Typed (M := M) s.w A s.z x)
    (small : PhysicalAgreement hM s A x) : PhysicalAgreement hM s a n := by
  apply PhysicalAgreement.of_raw hM
  intro forced compiled
  obtain ⟨B,C,raw,sB,sC,_,child,shell⟩ := CheckerQuantifiedForcing.from_checked hM all_ _ _ c.diagram.omega
    (HenkinRebase.natural_fields hM ty).2 sA head compiled
  cases all_
  · exact c.existential_row hM sA sB sC shell ty head tx (small.raw hM child)
  · obtain ⟨opposite,someCode,inside,someHead,outside⟩ := CheckerQuantifiedForcing.universal_parts (M := M) shell
    obtain ⟨negated,tn,negAgrees,negReads⟩ := c.negative hM sB inside (Matched.source hM tx (small.raw hM child))
    obtain ⟨e,exHead,te⟩ := HenkinUniversalTruth.exists_code hM c.diagram.omega (width_mem ty) sA tn
    have exAgrees := c.existential_row hM sA sB sC someHead te exHead tn negAgrees
    apply c.recover hM ty (c.negative hM sA outside (Matched.source hM te exAgrees))
    intro Q relation model t struc fn
    have allRead := CheckerQuotient.universal_reading hM c.diagram.omega c.diagram.zero ty sA head struc fn
    have exRead := CheckerQuotient.exists_reading hM c.diagram.omega c.diagram.zero te sA exHead struc fn
    constructor
    · intro holds counter
      obtain ⟨v,u,hv,update,no⟩ := exRead.mp counter
      exact (negReads Q relation model u struc (update.function_l I fn (width_mem ty) hv)).mp no
        (allRead.mp holds v u hv update)
    · intro absent
      apply allRead.mpr
      intro v u hv update
      apply Classical.byContradiction
      intro missing
      exact absent (exRead.mpr ⟨v,u,hv,update,(negReads Q relation model u struc
        (update.function_l I fn (width_mem ty) hv)).mpr missing⟩)

/-- Agreement of the original forcing compiler with every internally
typed matrix, in the one parent and assignment space of this construction. -/
theorem ComparisonModel.all_matrices {s} (c : ComparisonModel hM s) :
    ∀ a n, HenkinRebase.Typed (M := M) s.w a s.z n → PhysicalAgreement hM s a n := by
  apply physical_induction hM s c.product
  intro a n ty ih
  apply typed_cases hM c.diagram.omega ty
  · exact c.constant hM ty
  · exact fun eq _ _ => c.atom hM ty eq
  · exact fun x head sub tx => c.negation hM ty head tx (ih x sub a tx)
  · exact fun k x y head sx sy tx ty' => c.binary hM k ty head tx ty' (ih x sx a tx) (ih y sy a ty')
  · exact fun all_ x A head sub sA tx => c.binder hM all_ ty head sA tx (ih x sub A tx)

private theorem named_actions {w z F H P T X E R b B rep value before after tags}
    (d : Data hM w z F H P T X E R) (atName : AtName hM w z E b B rep value before after)
    (source : CheckerPointMembership.MatchList (M := M) w tags before) :
    CheckerPointMembership.MatchList (M := M) w
      (tags.map CheckerPointMembership.Action.underBinder ++ [.rebase 1 b B,.openName 0 rep B]) after := by
  obtain ⟨eqr,ls,one,mode,L,S,t,hl,su,name,frame,rfl⟩ := atName
  have nw := ((d.names rep).mp (((d.equality rep value).mp eqr).1)).1
  have n₁ := (HenkinAssignment.num_at (z ::: one ::: Fin.elim0) 1 1).mp (SourceInterpretation.read (z ::: one ::: Fin.elim0)
    (SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem (z ::: one ::: Fin.elim0)) 0 1 0
      (.hyp d.zero) (.hyp ((HenkinRebase.succ_at hM (z ::: one ::: Fin.elim0) 1 0).mpr su))))
  exact CheckerPointMembership.match_append _ (CheckerPointMembership.match_lift hM d.omega tags source hl)
    ⟨⟨rfl,rfl,n₁⟩,⟨rfl,rfl,d.zero,nw,mode,t,name,frame⟩,True.intro⟩

private theorem named_membership {w z F H P T X E R K B s x y a c p}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rs : Reached hM H s)
    (ak : (V).mem a K) (ck : (V).mem c K) (xa : (V).PairMember I x a E) (yc : (V).PairMember I y c E)
    (head : CheckerPointMembership.Membership (M := M) w z s (.inr x) (.inr y) p) :
    (V).PairMember I s p T ↔ (V).PairMember I a c B := by
  obtain ⟨t,u,⟨i,iw,xi,ti⟩,⟨j,jw,yj,uj⟩,atom,ty⟩ := head
  change x = i at xi
  change y = j at yj
  obtain rfl := xi
  obtain rfl := yj
  have atStage := HenkinAtomicTruth.holds_iff hM d qf rs iw jw ti uj atom ty
  have same := HenkinQuotient.membership_at_reps hM d quot ak ck xa yc
  have nx := ((d.equality x a).mp xa).1
  have ny := ((d.equality y c).mp yc).1
  exact atStage.symm.trans ⟨fun h => same.mp ((d.membership x y).mpr ⟨nx,ny,h⟩),
    fun h => ((d.membership x y).mp (same.mpr h)).2.2⟩

abbrev WitnessAt (w z width pred base params nil yr ar stage hit : (V).Domain) : Prop :=
  CheckerNamedOpening.Direct (M := M) w z width z stage pred hit
    (prefixNames (M := M) z (CheckerNamedOpening.NamedField (M := M) w base params) [yr,ar])
    (CheckerNamedOpening.NamedField (M := M) w base nil)

include hM in
private theorem collection_witness_query {m} (image : Bool) (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m)
    (term : Fin m) (x : Fin 12 → Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v a.w))
    (ez : ∀ i, ¬ (V).mem i (v a.z)) (nw : (V).mem (v a.count) (v a.w))
    (tw : (V).mem (v term) (v a.w)) (dw : (V).mem (v a.D) (v a.w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.collectionFields a term x))
    {yr ar wr stage hit}
    (applied : Applied (M := M) (v a.w) (v a.z) (v a.b)
      [.mixed (v (x 4)) (v a.nil) (v (x 3)) (v a.z) (v a.z) (v a.b)]
      (yr :: ar :: (if image then [wr] else [])) stage (v (x (if image then 2 else 1))) hit) :
    WitnessAt (M := M) (v a.w) (v a.z) (v (a.scopes 1)) (v a.predicate) (v a.b) (v a.D) (v a.nil) yr ar stage hit := by
  obtain ⟨count,table,nil,width,eq,pre,full⟩ := applied
  injection eq with sameOp
  injection sameOp with sameTable sameNil sameCount
  subst table
  subst nil
  subst count
  have uniq {i j k : (V).Domain} (u : (V).SuccessorOf j i) (t : (V).SuccessorOf k i) : j = k :=
    (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun y => (u y).trans (t y).symm)
  have e₀ := uniq ((HenkinRebase.succ_at hM v (x 3) a.count).mp row.2.2.2.1)
    ((HenkinRebase.succ_at hM v (a.scopes 0) a.count).mp chain.1)
  have first := (HenkinRebase.succ_at hM v (a.scopes 1) (a.scopes 0)).mp chain.2.1
  have second := (HenkinRebase.succ_at hM v (a.scopes 2) (a.scopes 1)).mp chain.2.2.1
  have third := (HenkinRebase.succ_at hM v (a.scopes 3) (a.scopes 2)).mp chain.2.2.2
  have position : width = v (a.scopes (if image then 3 else 2)) := by
    cases image with
    | false =>
      obtain ⟨s₁,⟨base,baseEq,one⟩,two⟩ := pre
      change base = v (x 3) at baseEq
      exact uniq ((uniq ((baseEq.trans e₀) ▸ one) first) ▸ two) second
    | true =>
      obtain ⟨s₂,⟨s₁,⟨base,baseEq,one⟩,two⟩,three⟩ := pre
      change base = v (x 3) at baseEq
      have atTwo := uniq ((uniq ((baseEq.trans e₀) ▸ one) first) ▸ two) second
      exact uniq (atTwo ▸ three) third
  rw [position] at full
  have atRow : Source.Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix (if image then 2 else 1)
      a.w a.count a.z (x 0) (x (if image then 2 else 1)) a.scopes) := by
    cases image
    · exact row.2.1
    · exact row.2.2.1
  refine CheckerCollectionProjection.at_site hM image v a.w a.z a.count (x 0) a.predicate
    (x (if image then 2 else 1)) a.scopes ow ez nw row.1 atRow (bound := wr) ?_ full
  intro k hk j sj c _ field
  obtain ⟨t,atK,name⟩ := field
  let e := k ::: j ::: t ::: v
  let r := fun i : Fin m => i.succ.succ.succ
  have cap := CheckerAtomReading.move (e := e) r (fun _ => rfl)
    (show Source.Formula.Realize (V).mem v (StructuralListSyntax.consCode a.w term a.D (x 4)) from row.2.2.2.2.1)
  rw [StructuralListSyntax.consCode_rename] at cap
  have ww := ForcingSeparationTrace.source_omega hM v a.w ((ConstructibleParameters.omega_at _ v a.w).mpr ow)
  have kw := (ww.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive (v a.count) nw k hk
  refine ⟨t,(HenkinAssignment.field_at e (r a.w) (r (x 4)) 1 2).mp (SourceInterpretation.read e ?_),name⟩
  exact StructuralListFieldCons.successor_backward (SourceInterpretation.zf hM e) (r a.w) (r term)
    (r a.D) (r (x 4)) 0 1 2 (.hyp ((ConstructibleParameters.omega_at _ e (r a.w)).mpr ow))
    (.hyp tw) (.hyp dw) (.hyp kw) (.hyp ((HenkinRebase.succ_at hM e 1 0).mpr sj))
    (.hyp cap) (.hyp ((HenkinAssignment.field_at e (r a.w) (r a.D) 0 2).mpr atK))

private theorem collection_operands {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m)
    (term : Fin m) (x : Fin 12 → Fin m) (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.collectionFields a term x)) :
    ∀ j, (V).mem ((v ∘ ForcingSchemaSeparation.ParentInputs (x 1) (x 2)) j) (v a.w) := by
  let Γ := SourceInterpretation.valuation (V).mem v
  have natural (site : Fin 3) (i : Fin m) (h : Source.Formula.Realize (V).mem v
      (SchemaAxiomCompilation.compiledMatrix site a.w a.count a.z (x 0) i a.scopes)) :
      (V).mem (v i) (v a.w) := SourceInterpretation.read v (Source.Derives.conjL (FormulaCodeProperties.guards _ _ _ _
        (SchemaAxiomCompilation.compiled_target_type site a.w a.count a.z (x 0) i a.scopes (.hyp h : Source.Derives Γ _))))
  intro j
  dsimp only [Function.comp_apply,ForcingSchemaSeparation.ParentInputs]
  split
  · exact natural 1 (x 1) row.2.1
  · exact natural 2 (x 2) row.2.2.1

/-- Every member of the domain has a witness in the Henkin parent which
satisfies every named instance of this same source predicate. -/
def WitnessesOn (w z E H T K B width pred base params nil domain : (V).Domain) : Prop :=
  ∀ t, (V).mem t K → (V).PairMember I t domain B → ∃ y, (V).mem y K ∧
    ∀ ar yr stage q, (V).PairMember I ar t E → (V).PairMember I yr y E → Reached hM H stage →
      WitnessAt (M := M) w z width pred base params nil yr ar stage q → (V).PairMember I stage q T

/-- Introduce Collection's actual universal premise in the Henkin diagram.
The supplied witness is tested on the unshifted original predicate. -/
private theorem collection_totality {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m)
    (term : Fin m) (x : Fin 12 → Fin m) {F H P T X E R K B domain}
    (d : Data hM (v a.w) (v a.z) F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) (v a.w) F) (base : Reached hM H (v a.b))
    (dk : (V).mem domain K) (nt : NameTerm (M := M) (v a.w) domain (v a.b) (v term))
    (tw : (V).mem (v term) (v a.w)) (dw : (V).mem (v a.D) (v a.w)) (nw : (V).mem (v a.count) (v a.w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.collectionFields a term x))
    (total : WitnessesOn hM (v a.w) (v a.z) E H T K B (v (a.scopes 1)) (v a.predicate) (v a.b) (v a.D) (v a.nil) domain) :
    (V).PairMember I (v a.b) (v (x 10)) T := by
  let xs := ForcingSchemaSeparation.ParentInputs (x 1) (x 2)
  have nat := collection_operands v a term x row
  have source := row.2.2.2.2.2.1
  have subs := row.2.2.2.2.2.2.2.1
  have allSubjects := (HenkinExistential.quantified_at v true a.w (x 8) (x 6)).mp source.2.2.2.2
  have graph := (value_at v ForcingCollectionAntecedent.inner a.w xs (x 8)).mp source.2.2.1
  obtain ⟨guard,ex,head,gGuard,gEx⟩ := binary_values hM 2 (ForcingCollectionPoint.boundMember 1)
    (ForcingCollectionPoint.rightOf ForcingCollectionAntecedent.inner) d.omega nat graph
  obtain ⟨p,exHead,gp⟩ := binder_value hM false (.var 0) d.omega nat gEx
  have eq : p = v (x 1) := gp.2
  subst p
  have mix := (HenkinAssignment.mixed_at v a.w (x 4) a.nil (x 3) a.z a.z a.b (x 6) (x 10)).mp subs.2.1
  let ops : List (Operation (V).Domain) := [.mixed (v (x 4)) (v a.nil) (v (x 3)) (v a.z) (v a.z) (v a.b)]
  have query : Applied (M := M) (v a.w) (v a.z) (v a.b) ops [] (v a.b) (v (x 6)) (v (x 10)) :=
    ⟨v (x 3),v (x 4),v a.nil,v (x 3),rfl,rfl,CheckerNamedOpening.root mix⟩
  have path : CheckerPointOpening.run hM (v a.w) ops (v (x 6)) (v (x 10)) := ⟨_,mix,rfl⟩
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty a.z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using d.zero
  have domainField := (HenkinAssignment.field_at v a.w (x 4) a.z term).mp (SourceInterpretation.read v
    (StructuralListFieldCons.zero_value (SourceInterpretation.zf hM v) a.w term a.D (x 4) a.z
      (.hyp ((ConstructibleParameters.omega_at _ v a.w).mpr d.omega)) (.hyp tw) (.hyp dw) (.hyp row.2.2.2.2.1) (.hyp empty)))
  refine (physical_binder_value hM true d quot qf base allSubjects ops path (HenkinMixedHeads.typed mix)
    (fun _ => True) ?_).mpr (fun _ _ => trivial)
  intro t ar stage out more tk rs opened atT walk
  apply iff_true_intro
  have atSubject := apply_binder hM true d.omega d.zero allSubjects query opened
  obtain ⟨l,r,actual,_,right⟩ := CheckerPointOpening.binary hM 2 d.omega d.zero head more walk
  obtain ⟨tl,tr⟩ := binary_types hM 2 d.omega actual opened.1
  obtain ⟨atGuard,atEx⟩ := apply_binary hM 2 d.omega head actual atSubject
  apply (HenkinImplicationTruth.iff_imp hM d qf rs tl tr opened.1 actual).mpr
  intro inside
  obtain ⟨c,D,nil,width,opEq,_,_,_,gm,bound,_⟩ := atGuard
  injection opEq with sameOp
  injection sameOp with sameD sameNil sameCount
  subst D
  obtain ⟨one,s₁⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) (v a.z)
  have arNat := ((d.names ar).mp ((d.equality ar t).mp atT.1).1).1
  have domainNat := ((d.names domain).mp ((quot.names domain).mp dk).1).1
  have guardHead := CheckerPointMembership.at_column hM 1 d.omega d.zero (CheckerPointMembership.next_num hM (k := 0) d.zero s₁)
    nat gGuard gm arNat domainNat (fun hi => bound _ hi ar arNat (Or.inl ⟨rfl,rfl⟩))
    (fun hi => bound _ hi domain domainNat (Or.inr ⟨v a.z,s₁,v term,domainField,nt⟩))
  have domainEq := HenkinCongruence.refl hM d ((quot.names domain).mp dk).1
  have member := (named_membership hM d quot qf rs tk dk atT.1 domainEq guardHead).mp inside
  obtain ⟨y,yk,ok⟩ := total t tk member
  obtain ⟨later,q,after,rl,inst,atY,_⟩ := open_at_element hM false d quot rs exHead right tr yk
  have atWitness := apply_binder hM false d.omega d.zero exHead atEx inst
  have original := collection_witness_query hM false v a term x d.omega d.zero nw tw dw chain row (wr := domain) atWitness
  exact close_exists hM d qf rs rl tr atY.1 inst (ok ar y later q atT.1 atY.1 rl original)

/-- One set of the coded ground bounds witnesses on the entire prescribed
domain. Every witness carries the checked instance of the original matrix
at its actual substitution table. -/
def CollectionAt (w z E H T K B L b domain second width pred params nil : (V).Domain) (first : List (Operation (V).Domain)) : Prop :=
  ∃ W wr bs boundOps, (V).mem W K ∧ AtName hM w z E b bs wr W first boundOps ∧
    ∃ (ne : ∃ u, (V).mem u K) (α U : (CodedConstructibleGround.onCode hM K B ne).Carrier .set),
    InnerModel.J_d (M := Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)) α U ∧
    (V).mem U.val L ∧ ∀ a, (V).mem a K → (V).PairMember I a domain B → ∃ ar s subjectOps y yr final after hit,
      AtName hM w z E bs s ar a boundOps subjectOps ∧ (V).mem y K ∧ (V).PairMember I y W B ∧
      ((V).mem y L → (V).PairMember I y U.val B) ∧ AtName hM w z E s final yr y subjectOps after ∧
      Reached hM H final ∧ (V).PairMember I final hit T ∧ Applied (M := M) w z b first [yr,ar,wr] final second hit ∧
      WitnessAt (M := M) w z width pred b params nil yr ar final hit

private theorem collection_at_domain {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m)
    (term : Fin m) (x : Fin 12 → Fin m) {F H P T X E R K B L J ne base seed domain}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J)
    (d : Data hM (v a.w) (v a.z) F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) (v a.w) F) (initial : (V).PairMember I (v a.z) base H)
    (label : HenkinTrajectory.Label (M := M) base (v a.z) (v a.z) seed) (dk : (V).mem domain K)
    (nt : NameTerm (M := M) (v a.w) domain (v a.b) (v term)) (tw : (V).mem (v term) (v a.w))
    (dw : (V).mem (v a.D) (v a.w)) (nw : (V).mem (v a.count) (v a.w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.collectionFields a term x))
    (total : (V).PairMember I (v a.b) (v (x 10)) T) :
    let ops : List (Operation (V).Domain) := [.mixed (v (x 4)) (v a.nil) (v (x 3)) (v a.z) (v a.z) (v a.b)]
    CollectionAt hM (v a.w) (v a.z) E H T K B L (v a.b) domain (v (x 2)) (v (a.scopes 1)) (v a.predicate) (v a.D) (v a.nil) ops := by
  have atSource {yr ar wr stage hit} := collection_witness_query hM true v a term x d.omega d.zero nw tw dw chain row
    (yr := yr) (ar := ar) (wr := wr) (stage := stage) (hit := hit)
  have nat := collection_operands v a term x row
  obtain ⟨_,_,_,_,cons,source,sub,children,proved⟩ := row
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega a.w) := .hyp ((ConstructibleParameters.omega_at _ v a.w).mpr d.omega)
  let xs := ForcingSchemaSeparation.ParentInputs (x 1) (x 2)
  have familyGraph := (value_at v ForcingCollectionAntecedent.right a.w xs (x 7)).mp source.2.1
  obtain ⟨body,outer,gbody⟩ := binder_value hM false ForcingCollectionFamilyOpening.familyBody d.omega nat familyGraph
  obtain ⟨point,allSubjects,gpoint⟩ := binder_value hM true ForcingCollectionFamilyOpening.familyPoint d.omega nat gbody
  obtain ⟨guard,exist,implication,gGuard,gExist⟩ := binary_values hM 2 (ForcingCollectionPoint.boundMember 2)
    (ForcingCollectionPoint.rightOf ForcingCollectionFamilyOpening.familyPoint) d.omega nat gpoint
  obtain ⟨pair,exWitness,gpair⟩ := binder_value hM false ForcingCollectionFamilyOpening.seedPoint d.omega nat gExist
  obtain ⟨member,hole,conjunction,gMember,gHole⟩ := binary_values hM 0 (ForcingCollectionPoint.boundMember 2)
    (.var 1) d.omega nat gpair
  have eq : hole = v (x 2) := gHole.2
  subst hole
  let ops : List (Operation (V).Domain) := [.mixed (v (x 4)) (v a.nil) (v (x 3)) (v a.z) (v a.z) (v a.b)]
  have root := (HenkinAssignment.mixed_at v a.w (x 4) a.nil (x 3) a.z a.z a.b (x 5) (x 9)).mp sub
  have left := (HenkinAssignment.mixed_at v a.w (x 4) a.nil (x 3) a.z a.z a.b (x 6) (x 10)).mp children.2.1
  have right := (HenkinAssignment.mixed_at v a.w (x 4) a.nil (x 3) a.z a.z a.b (x 7) (x 11)).mp children.2.2
  have ty := HenkinMixedHeads.typed right
  have reached := HenkinGroundTruth.all_scopes hM d qf initial label (v a.b) (HenkinRebase.natural_fields hM ty).1
  have hit := HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory
    (HenkinMixedHeads.typed left) ty (HenkinMixedHeads.typed root) ((HenkinBinary.head_at v 2 a.w (x 10) (x 11) (x 9)).mp children.1)
    total (provable hM d reached (HenkinMixedHeads.typed root) ((HenkinAssignment.proven_at v a.w a.z a.b (x 9)).mp proved))
  have path : CheckerPointOpening.run hM (v a.w) ops (v (x 7)) (v (x 11)) := ⟨_,right,rfl⟩
  have direct : Applied (M := M) (v a.w) (v a.z) (v a.b) ops [] (v a.b) (v (x 7)) (v (x 11)) :=
    ⟨v (x 3),v (x 4),v a.nil,v (x 3),rfl,rfl,CheckerNamedOpening.root right⟩
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty a.z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using d.zero
  have fDomain := (HenkinAssignment.field_at v a.w (x 4) a.z term).mp (SourceInterpretation.read v
    (StructuralListFieldCons.zero_value zf a.w term a.D (x 4) a.z omega (.hyp tw) (.hyp dw) (.hyp cons) (.hyp empty)))
  obtain ⟨W,wr,bs,_,bops,_,wk,br,bt,bhit,bi,atB,bp⟩ :=
    open_binder hM false (wanted := domain) d quot qf reached outer ops path ty hit (by simp)
  have bDirect := apply_binder hM false d.omega d.zero outer direct bi
  let N := CodedConstructibleGround.onCode hM K B ne
  let zK := ModelTransfer.project_models_iff.mp parentZF
  let kp := ZF.models_kpi_l zK
  obtain ⟨cut,trace⟩ := InnerModel.jl_trace_l zK (⟨W,wk⟩ : N.Carrier .set)
  obtain ⟨α,U,stage,cover⟩ := InnerModel.l_bound_l kp (fun y hy => ((trace y).mp hy).2)
  have inL := (pres.1 U.val).mpr ⟨U.property,(CodedConstructibleGround.domain_agrees hM parentZF U).mpr
    (InnerModel.l_layer_l kp stage)⟩
  refine ⟨W,wr,bs,bops,wk,atB,ne,α,U,stage,inL,?_⟩
  intro A hk memberA
  obtain ⟨_,ar,s,_,subjectOps,fix,_,rs,st,sh,si,atA,sp⟩ :=
    open_binder hM true d quot qf br allSubjects bops bp bt bhit (fun _ => hk)
  rw [fix rfl] at atA
  have sDirect := apply_binder hM true d.omega d.zero allSubjects bDirect si
  obtain ⟨g,e,phys,_,pe⟩ := CheckerPointOpening.binary hM 2 d.omega d.zero implication subjectOps sp
  obtain ⟨tg,te⟩ := binary_types hM 2 d.omega phys st
  obtain ⟨atGuard,atExists⟩ := apply_binary hM 2 d.omega implication phys sDirect
  obtain ⟨count₀,table₀,nil₀,width,opEq,_,colD,colS,mix,bound,_⟩ := atGuard
  dsimp only [ops] at opEq
  injection opEq with sameOp
  injection sameOp with sameTable sameNil sameCount
  subst table₀
  subst nil₀
  subst count₀
  obtain ⟨one,s₁⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) (v a.z)
  obtain ⟨two,s₂⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) one
  have n₁ := CheckerPointMembership.next_num hM (k := 0) d.zero s₁
  have n₂ := CheckerPointMembership.next_num hM n₁ s₂
  have na := ((d.names ar).mp ((d.equality ar A).mp atA.1).1).1
  have nd := ((d.names domain).mp ((quot.names domain).mp dk).1).1
  have guardAtom := CheckerPointMembership.at_column hM 2 d.omega d.zero n₂ nat gGuard mix na nd
    (fun inside => bound _ inside ar na (Or.inl ⟨rfl,rfl⟩))
    (fun inside => bound _ inside domain nd (Or.inr ⟨one,s₂,Or.inr ⟨v a.z,s₁,v term,fDomain,nt⟩⟩))
  have domainEq := HenkinCongruence.refl hM d ((quot.names domain).mp dk).1
  have guardHit := (named_membership hM d quot qf rs hk dk atA.1 domainEq guardAtom).mpr memberA
  have yes := HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tg te st phys guardHit sh
  obtain ⟨y,yr,final,_,after,_,yk,rf,ft,fhit,fi,atY,fp⟩ :=
    open_binder hM false (wanted := domain) d quot qf rs exWitness subjectOps pe te yes (by simp)
  have fDirect := apply_binder hM false d.omega d.zero exWitness atExists fi
  obtain ⟨memb,matrix,physAnd,walk,_⟩ := CheckerPointOpening.binary hM 0 d.omega d.zero conjunction after fp
  obtain ⟨tm,tx⟩ := binary_types hM 0 d.omega physAnd ft
  obtain ⟨hm,hx⟩ := (conjunction_truth hM d rf tm tx ft physAnd).mp fhit
  have start : CheckerPointMembership.MatchList (M := M) (v a.w) [.parameters 0 (v a.b)] ops :=
    ⟨⟨rfl,d.zero,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,True.intro⟩
  have tags : CheckerPointMembership.MatchList (M := M) (v a.w)
      (CheckerPointMembership.pointActions (v a.b) bs s final wr ar yr) after :=
    named_actions hM d atY (named_actions hM d atA (named_actions hM d atB start))
  have inside := (named_membership hM d quot qf rf yk wk atY.1 atB.1
    (CheckerPointMembership.at_names hM true d.omega d.zero nat gMember tags walk)).mp hm
  have smaller (ly : (V).mem y L) : (V).PairMember I y U.val B := by
    let obj : N.Carrier .set := ⟨y,yk⟩
    exact cover obj ((trace obj).mpr ⟨inside,(CodedConstructibleGround.domain_agrees hM parentZF obj).mp ((pres.1 y).mp ly).2⟩)
  have applied := (apply_binary hM 0 d.omega conjunction physAnd fDirect).2
  exact ⟨ar,s,subjectOps,y,yr,final,after,matrix,atA,yk,inside,smaller,atY,rf,hx,applied,atSource applied⟩

/-- Project the bounded child relation in the very Jensen ground used by the
checker.  The positive domain and its Collection witnesses initially live
in the parent.  Only the bounded graph for the child is required in L. -/
theorem CollectionAt.project {w z E H T K B L J b D second width pred params nil ops}
    {ne : ∃ a, (V).mem a K} (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (domain : (V).mem D K)
    (A : {a // (V).mem a L}) (test : (V).Domain → (V).Domain → Prop)
    (positive : ∀ x, (V).mem x K → ((V).PairMember I x D B ↔
      (V).PairMember I x A.val B ∧ ∃ y, (V).mem y L ∧ test x y))
    (collection : CollectionAt hM w z E H T K B L b D second width pred params nil ops)
    (read : ∀ {x ar y yr final hit}, (V).mem x K → (V).mem y K → (V).PairMember I ar x E → (V).PairMember I yr y E →
      Reached hM H final → (V).PairMember I final hit T →
      WitnessAt (M := M) w z width pred b params nil yr ar final hit → (V).mem y L ∧ test x y)
    (bounded : let N := CodedConstructibleGround.onCode hM L J ⟨A.val,A.property⟩
      ∀ U : N.Carrier .set, ∃ F : N.Carrier .set, ∀ x y : N.Carrier .set,
        (Project.FirstOrderSemantics.reduct N).mem x A → (Project.FirstOrderSemantics.reduct N).mem y U →
        (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember N x y F ↔ test x.val y.val)) :
    (V).mem D L := by
  let N := CodedConstructibleGround.onCode hM L J ⟨A.val,A.property⟩
  let K₀ := CodedConstructibleGround.onCode hM K B ne
  have zfL : FirstOrder.Theory.Models N nativeZF := fun p hp =>
    (CodedConstructibleGround.same_L hM parentZF pres p).mp (ConstructibleSource.model_zf parentZF p hp)
  have trans {x} (hx : (V).mem x K) (a : N.Carrier .set) (edge : (V).PairMember I x a.val B) : (V).mem x L := by
    let ak := CodedConstructibleGround.inParent hM pres a
    let xk : K₀.Carrier .set := ⟨x,hx⟩
    have la := (CodedConstructibleGround.domain_agrees hM parentZF ak).mp ((pres.1 a.val).mp a.property).2
    have lx := InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp parentZF))
      la (show (Project.FirstOrderSemantics.reduct K₀).mem xk ak from edge)
    exact (pres.1 x).mpr ⟨hx,(CodedConstructibleGround.domain_agrees hM parentZF xk).mpr lx⟩
  obtain ⟨_,_,_,_,_,_,_,_,U,_,ul,atSubject⟩ := collection
  let bound : N.Carrier .set := ⟨U.val,ul⟩
  obtain ⟨F,graph⟩ := bounded bound
  let env : Env (Project.FirstOrderSemantics.reduct N) 2 := (⟨fun _ => F, fun _ => A⟩ : Env _ 1).push bound
  let projection : Project.UnarySchema 2 := ⟨Project.Formula.existsMem (.bound 1)
    (Project.Formula.orderedPairMem YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowskiProject.convention
      (.bound 1) .newest (.bound 3)), by simp -implicitDefEqProofs⟩
  obtain ⟨S,separated⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp zfL) projection env A
  have members (x : N.Carrier .set) : (Project.FirstOrderSemantics.reduct N).mem x S ↔
      (Project.FirstOrderSemantics.reduct N).mem x A ∧ ∃ y : N.Carrier .set,
        (Project.FirstOrderSemantics.reduct N).mem y bound ∧ test x.val y.val := by
    have law := separated x
    simp only [projection,Project.Formula.satisfies_existsMem_iff,
      Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation zfL)] at law
    refine law.trans ⟨fun ⟨inA,y,inside,pair⟩ => ⟨inA,y,inside,(graph x y inA inside).mp pair⟩,?_⟩
    exact fun ⟨inA,y,inside,ok⟩ => ⟨inA,y,inside,(graph x y inA inside).mpr ok⟩
  have same := (ModelTransfer.extensionality parentZF).eq_of_same_members
    (⟨D,domain⟩ : K₀.Carrier .set) (CodedConstructibleGround.inParent hM pres S) (by
      intro x
      constructor
      · intro xd
        have xa := ((positive x.val x.property).mp xd).1
        let xL : N.Carrier .set := ⟨x.val,trans x.property A xa⟩
        obtain ⟨_,_,_,y,_,_,_,_,nameX,inK,_,cut,nameY,stage,hit,_,original⟩ := atSubject x.val x.property xd
        obtain ⟨yl,ok⟩ := read x.property inK nameX.1 nameY.1 stage hit original
        have found := (members xL).mpr ⟨(pres.2 _ _).mpr ⟨xL.property,A.property,xa⟩,
          ⟨y,yl⟩,(pres.2 _ _).mpr ⟨yl,ul,cut yl⟩,ok⟩
        exact ((pres.2 _ _).mp found).2.2
      · intro xs
        let xL : N.Carrier .set := ⟨x.val,trans x.property S xs⟩
        obtain ⟨xa,y,_,ok⟩ := (members xL).mp ((pres.2 _ _).mpr ⟨xL.property,S.property,xs⟩)
        exact (positive x.val x.property).mpr ⟨((pres.2 _ _).mp xa).2.2,y.val,y.property,ok⟩)
  have eq : D = S.val := congrArg Subtype.val same
  exact eq.symm ▸ S.property

def FilterAt (w z E H T K B b parent : (V).Domain) (first : List (Operation (V).Domain)) (xs : Fin 3 → (V).Domain) :=
  ∃ pr ps pop C cr cs cop, AtName hM w z E b ps pr parent first pop ∧
    (V).mem C K ∧ AtName hM w z E ps cs cr C pop cop ∧
    ∀ a, (V).mem a K → ∃ ar s ops left inside pred, AtName hM w z E cs s ar a cop ops ∧
      Reached hM H s ∧ HenkinRebase.Typed (M := M) w z s pred ∧ CheckerPointOpening.run hM w ops (xs 0) pred ∧
      Applied (M := M) w z b first [ar,cr,pr] s (xs 0) pred ∧
      (∃ l r, Value (M := M) (ForcingCollectionPoint.leftOf pointEquation) w xs l ∧
        Value (M := M) (ForcingCollectionPoint.leftOf (ForcingCollectionPoint.rightOf pointEquation)) w xs r ∧
        CheckerPointOpening.run hM w ops l left ∧ CheckerPointOpening.run hM w ops r inside) ∧
      ((V).PairMember I s left T ↔ (V).PairMember I a C B) ∧
      ((V).PairMember I s inside T ↔ (V).PairMember I a parent B) ∧
      ((V).PairMember I a C B ↔ (V).PairMember I a parent B ∧ (V).PairMember I s pred T)

/-- Apply one checked ground scheme to a *prescribed* element, retaining
the same original predicate and all its parameter substitutions. -/
theorem separation_at_element {m} (v : Fin m → (V).Domain) {w z b count raw full D nil : Fin m} {scopes}
    (g : GroundInstance (SourceInterpretation.valuation (V).mem v) w z b count raw full D nil scopes)
    {F H P T X E R K B base seed} (d : Data hM (v w) (v z) F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) (v w) F)
    (initial : (V).PairMember I (v z) base H) (label : HenkinTrajectory.Label (M := M) base (v z) (v z) seed)
    {parent} (inK : (V).mem parent K) :
    let first : List (Operation (V).Domain) := [.mixed (v D) (v nil) (v count) (v z) (v z) (v b)]
    FilterAt hM (v w) (v z) E H T K B (v b) parent first (v ∘ ForcingSchemaSeparation.ParentInputs g.matrix g.copy) := by
  let xs := ForcingSchemaSeparation.ParentInputs g.matrix g.copy
  have matrix := SchemaAxiomCompilation.compiled_target_type 0 w count z raw g.matrix scopes g.matrixRow
  have mn : (V).mem (v g.matrix) (v w) := SourceInterpretation.read v (Source.Derives.conjL (FormulaCodeProperties.guards _ _ _ _ matrix))
  have same : v g.copy = v g.matrix := SourceInterpretation.read v g.sameMatrix
  have nat (i : Fin 3) : (V).mem (v (xs i)) (v w) := by
    dsimp only [xs,ForcingSchemaSeparation.ParentInputs]
    split
    · exact mn
    · exact same.symm ▸ mn
  have graph := (value_at v (SchemaAxiomAssembly.coreProgram false) w xs g.core).mp (SourceInterpretation.read v g.template)
  obtain ⟨e,allParent,ge⟩ := binder_value hM true ForcingSchemaSeparation.separationParentBody d.omega nat graph
  obtain ⟨f,existsSet,gf⟩ := binder_value hM false filteredEquation d.omega nat ge
  obtain ⟨point,allPoint,gp⟩ := equation_point hM d.omega nat gf
  obtain ⟨l,r,both,iffHead,andHead,gl,gr⟩ := source_point hM d.omega nat gp
  have initialMix := (HenkinAssignment.mixed_at v w D nil count z z b g.core g.query).mp (SourceInterpretation.read v g.atParameters)
  let first : List (Operation (V).Domain) := [.mixed (v D) (v nil) (v count) (v z) (v z) (v b)]
  have root : CheckerPointOpening.run hM (v w) first (v g.core) (v g.query) := ⟨_,initialMix,rfl⟩
  have ty := HenkinMixedHeads.typed initialMix
  have reached := HenkinGroundTruth.all_scopes hM d qf initial label (v b) (HenkinRebase.natural_fields hM ty).1
  have hit := provable hM d reached ty ((HenkinAssignment.proven_at v w z b g.query).mp (SourceInterpretation.read v g.proof))
  have direct : Applied (M := M) (v w) (v z) (v b) first [] (v b) (v g.core) (v g.query) :=
    ⟨v count,v D,v nil,v count,rfl,rfl,CheckerNamedOpening.root initialMix⟩
  obtain ⟨_,pr,ps,pq,pop,fix,_,rp,tp,hp,instanceP,atParent,pp⟩ :=
    open_binder hM true d quot qf reached allParent first root ty hit (fun _ => inK)
  rw [fix rfl] at atParent
  have dP := apply_binder hM true d.omega d.zero allParent direct instanceP
  obtain ⟨C,cr,cs,cq,cop,_,hc,rc,tc,hq,instanceC,atC,pc⟩ :=
    open_binder hM false (wanted := parent) d quot qf rp existsSet pop pp tp hp (by simp)
  have dC := apply_binder hM false d.omega d.zero existsSet dP instanceC
  refine ⟨pr,ps,pop,C,cr,cs,cop,atParent,hc,atC,?_⟩
  intro a ha
  obtain ⟨_,ar,s,q,ops,fix,_,rs,tq,hq',instanceA,atA,pq'⟩ :=
    open_binder hM true d quot qf rc allPoint cop pc tc hq (fun _ => ha)
  rw [fix rfl] at atA
  obtain ⟨left,right,hr,pl,pr'⟩ := CheckerPointOpening.binary hM 3 d.omega d.zero iffHead ops pq'
  obtain ⟨inside,pred,hc',pi,pp'⟩ := CheckerPointOpening.binary hM 0 d.omega d.zero andHead ops pr'
  have dA := apply_binder hM true d.omega d.zero allPoint dC instanceA
  have dBoth := (apply_binary hM 3 d.omega iffHead hr dA).2
  have dPred := (apply_binary hM 0 d.omega andHead hc' dBoth).2
  obtain ⟨tl,tr⟩ := binary_types hM 3 d.omega hr tq
  obtain ⟨ti,tp'⟩ := binary_types hM 0 d.omega hc' tr
  have start : CheckerPointMembership.MatchList (M := M) (v w) [.parameters 0 (v b)] first :=
    ⟨⟨rfl,d.zero,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,True.intro⟩
  have tags : CheckerPointMembership.MatchList (M := M) (v w)
      (CheckerPointMembership.pointActions (v b) ps cs s pr cr ar) ops :=
    named_actions hM d atA (named_actions hM d atC (named_actions hM d atParent start))
  have member := named_membership hM d quot qf rs ha hc atA.1 atC.1
    (CheckerPointMembership.at_names hM false d.omega d.zero nat gl tags pl)
  have product := named_membership hM d quot qf rs ha inK atA.1 atParent.1
    (CheckerPointMembership.at_names hM true d.omega d.zero nat gr tags pi)
  exact ⟨ar,s,ops,left,inside,pred,atA,rs,tp',pp',dPred,⟨l,r,gl,gr,pl,pi⟩,member,product,
    member.symm.trans ((membership_equation hM d rs tl ti tp' tr tq hc' hr hq').trans (and_congr product Iff.rfl))⟩

/-- Read the unshifted matrix under its original numerical parameter list. -/
def WitnessReading (w z E H T K width pred base params nil : (V).Domain)
    (test : (V).Domain → (V).Domain → Prop) :=
  ∀ {x y ar yr stage q}, (V).mem x K → (V).mem y K → (V).PairMember I ar x E → (V).PairMember I yr y E →
    Reached hM H stage → WitnessAt (M := M) w z width pred base params nil yr ar stage q →
    ((V).PairMember I stage q T ↔ test x y)

include hM in
private theorem separation_source_query {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m)
    (x : Fin 6 → Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v a.w))
    (ez : ∀ i, ¬ (V).mem i (v a.z)) (nw : (V).mem (v a.count) (v a.w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.fields a x)) {ar cr pr stage hit}
    (applied : Applied (M := M) (v a.w) (v a.z) (v a.b)
      [.mixed (v a.D) (v a.nil) (v a.count) (v a.z) (v a.z) (v a.b)] [ar,cr,pr] stage (v (x 2)) hit) :
    CheckerNamedOpening.Direct (M := M) (v a.w) (v a.z) (v (a.scopes 0)) (v a.z) stage (v a.predicate) hit
      (CheckerNamedOpening.push (M := M) (v a.z) ar (CheckerNamedOpening.NamedField (M := M) (v a.w) (v a.b) (v a.D)))
      (CheckerNamedOpening.NamedField (M := M) (v a.w) (v a.b) (v a.nil)) := by
  obtain ⟨count,table,nil,width,eq,pre,full⟩ := applied
  injection eq with sameOp
  injection sameOp with sameTable sameNil sameCount
  subst table
  subst nil
  subst count
  obtain ⟨two,⟨one,⟨base,baseEq,s₀⟩,s₁⟩,s₂⟩ := pre
  change base = v a.count at baseEq
  have uniq {i j k : (V).Domain} (u : (V).SuccessorOf j i) (t : (V).SuccessorOf k i) : j = k :=
    (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun y => (u y).trans (t y).symm)
  have h₀ := uniq (baseEq ▸ s₀) ((HenkinRebase.succ_at hM v (a.scopes 0) a.count).mp chain.1)
  have h₁ := uniq (h₀ ▸ s₁) ((HenkinRebase.succ_at hM v (a.scopes 1) (a.scopes 0)).mp chain.2.1)
  have h₂ := uniq (h₁ ▸ s₂) ((HenkinRebase.succ_at hM v (a.scopes 2) (a.scopes 1)).mp chain.2.2.1)
  rw [h₂] at full
  refine CheckerCollectionProjection.direct_at hM v 0 a.w a.z a.count (x 0) a.predicate (x 2) a.scopes
    ow row.1 row.2.1 ?_ full
  intro l u s g same state i hi c _ name
  obtain ⟨j,edge,wide⟩ := CheckerCompactSchema.field_edge hM u (s a.w) (s a.z) (s a.count) g (s ∘ a.scopes)
    ((same a.w).symm ▸ ow) ((same a.z).symm ▸ ez) (by simpa only [same] using nw) state
    (seed := CheckerNamedOpening.NamedField (M := M) (v a.w) (v a.b) (v a.D)) (child := ar) (cond := cr) (pair := pr)
    (by simpa only [Function.comp_apply,same] using! hi) ((same a.z).symm ▸ name)
  exact ⟨j,edge,(same a.z) ▸ wide⟩

attribute [local irreducible] HenkinRebase.Typed in
/-- Separate the positive subjects of the existential in the parent, using
the checked scheme and its first embedding at the prescribed set. -/
private theorem positive_at {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m) (x : Fin 6 → Fin m)
    {F H P T X E R K B base seed body parent}
    (d : Data hM (v a.w) (v a.z) F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) (v a.w) F)
    (initial : (V).PairMember I (v a.z) base H) (label : HenkinTrajectory.Label (M := M) base (v a.z) (v a.z) seed)
    (nw : (V).mem (v a.count) (v a.w)) (pk : (V).mem parent K)
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes))
    (row : Source.Formula.Realize (V).mem v (CheckerGroundInstance.fields a x))
    (head : HenkinExistential.Quantified (M := M) false (v a.w) body (v a.predicate))
    (test : (V).Domain → (V).Domain → Prop)
    (reads : WitnessReading hM (v a.w) (v a.z) E H T K (v (a.scopes 1)) body (v a.b) (v a.D) (v a.nil) test) :
    ∃ D, (V).mem D K ∧ ∀ t, (V).mem t K →
      ((V).PairMember I t D B ↔ (V).PairMember I t parent B ∧ ∃ y, (V).mem y K ∧ test t y) := by
  obtain ⟨pr,_,_,D,cr,_,_,_,dk,_,every⟩ := separation_at_element hM v
    (CheckerGroundInstance.instanceOf (M := M) row) d quot qf initial label pk
  refine ⟨D,dk,?_⟩
  intro t tk
  obtain ⟨ar,stage,_,_,_,q,atT,reached,_,_,applied,_,_,_,equation⟩ := every t tk
  have direct := separation_source_query hM v a x d.omega d.zero nw chain row applied
  obtain ⟨tab,free,mix,bounds,fields⟩ := direct
  let ops : List (Operation (V).Domain) := [.mixed tab free (v (a.scopes 0)) (v a.z) (v a.z) stage]
  have root : CheckerPointOpening.run hM (v a.w) ops (v a.predicate) q := ⟨_,mix,rfl⟩
  have su := (HenkinRebase.succ_at hM v (a.scopes 1) (a.scopes 0)).mp chain.2.1
  refine equation.trans (and_congr Iff.rfl (physical_binder_value hM false d quot qf reached head ops root
    (HenkinMixedHeads.typed mix) (test t) ?_))
  intro y yr later code after yk next inst atY _
  exact reads tk yk atT.1 atY.1 next
    (CheckerNamedOpening.binder hM false d.omega d.zero su head ⟨tab,free,mix,bounds,fields⟩ inst)

def AllFiltersAt (omega zero E H T K B product : (V).Domain) :=
  ∀ {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m), v a.w = omega → v a.z = zero →
    Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes) →
    HenkinRebase.Typed (M := M) omega (v (a.scopes 0)) zero (v a.predicate) →
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D) →
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil) →
    ∃ e : Fin (m+6) → (V).Domain, (∀ i, e (HornBinderSyntax.old 6 i) = v i) ∧
      Source.Formula.Realize (V).mem e (CheckerGroundInstance.fields (a.map (HornBinderSyntax.old 6)) (HornBinderSyntax.slot 6)) ∧
      FilterAt hM omega zero E H T K B (v a.b) product
        [.mixed (v a.D) (v a.nil) (v a.count) zero zero (v a.b)]
        (e ∘ ForcingSchemaSeparation.ParentInputs (HornBinderSyntax.slot 6 2) (HornBinderSyntax.slot 6 3))

private def sites : Fin 4 → Fin 11 := 7 ::: 8 ::: 9 ::: 10 ::: Fin.elim0
private def slots : CheckerGroundInstance.Input 11 := ⟨0,1,2,3,4,5,6,sites⟩

/-- One numerical substitution for the whole internally finite prefix of the
actual assignment. Every matrix at this arity uses this same table. -/
def AssignedFilters (w z E H T K B L product : (V).Domain) :=
  ∀ f, (V).IsSetFunctionFromTo I f w L → ∀ n, (V).mem n w →
    (∃ ne, let G := Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)
      ∃ α U : G.Domain, InnerModel.J_d (M := G) α U ∧ (V).PairMember I product U.val B ∧
        (∀ x : G.Domain, (V).PairMember I x.val product B → G.mem x U) ∧
        ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).PairMember I a U.val B) ∧
    ∃ b D nil s₀ s₁ s₂ s₃, (V).SuccessorOf s₀ n ∧ (V).SuccessorOf s₁ s₀ ∧
      (V).SuccessorOf s₂ s₁ ∧ (V).SuccessorOf s₃ s₂ ∧ Reached hM H b ∧
      HenkinNameList.Terms (M := M) w z b n D ∧ HenkinNameList.Terms (M := M) w z b z nil ∧
      (∀ i, (V).mem i n → ∀ t, HenkinNameList.Field (M := M) w D i t ↔
        ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t) ∧
      ∀ p, HenkinRebase.Typed (M := M) w s₀ z p →
        let v : Fin 11 → (V).Domain := w ::: z ::: b ::: n ::: p ::: D ::: nil ::: s₀ ::: s₁ ::: s₂ ::: s₃ ::: Fin.elim0
        ∃ e : Fin 17 → (V).Domain, (∀ i, e (HornBinderSyntax.old 6 i) = v i) ∧
          Source.Formula.Realize (V).mem e (CheckerGroundInstance.fields (slots.map (HornBinderSyntax.old 6)) (HornBinderSyntax.slot 6)) ∧
          FilterAt hM w z E H T K B b product [.mixed D nil n z z b]
            (e ∘ ForcingSchemaSeparation.ParentInputs (HornBinderSyntax.slot 6 2) (HornBinderSyntax.slot 6 3))

private theorem assign_filters {w z F H P T X E R K B base seed L product}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (initial : (V).PairMember I z base H)
    (label : HenkinTrajectory.Label (M := M) base z z seed) {rel ne}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L rel) (prodL : (V).mem product L)
    (filter : AllFiltersAt hM w z E H T K B product) : AssignedFilters hM w z E H T K B L product := by
  intro f fn n nw
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  refine ⟨⟨ne,ConstructibleAssignmentBound.layer hM zf pres hw prodL fn nw⟩,?_⟩
  have widen : (V).IsSetFunctionFromTo I f w K := ⟨fn.1,fn.2.1,fun i hi => by
    obtain ⟨a,ha,edge⟩ := fn.2.2 i hi
    exact ⟨a,((pres.1 a).mp ha).1,edge⟩⟩
  obtain ⟨b,D,nil,rb,dt,nt,fields⟩ := HenkinNameList.at_scope hM d quot qf initial label widen nw
  obtain ⟨s₀,sn,n₀⟩ := hw.1.2 n nw
  obtain ⟨s₁,s₀',n₁⟩ := hw.1.2 s₀ n₀
  obtain ⟨s₂,s₁',n₂⟩ := hw.1.2 s₁ n₁
  obtain ⟨s₃,s₂',_⟩ := hw.1.2 s₂ n₂
  refine ⟨b,D,nil,s₀,s₁,s₂,s₃,sn,s₀',s₁',s₂',rb,dt,nt,fields,?_⟩
  intro p tp
  let v : Fin 11 → (V).Domain := w ::: z ::: b ::: n ::: p ::: D ::: nil ::: s₀ ::: s₁ ::: s₂ ::: s₃ ::: Fin.elim0
  exact filter v slots rfl rfl
    ⟨(HenkinRebase.succ_at hM v 7 3).mpr sn,(HenkinRebase.succ_at hM v 8 7).mpr s₀',
      (HenkinRebase.succ_at hM v 9 8).mpr s₁',(HenkinRebase.succ_at hM v 10 9).mpr s₂'⟩ tp
    ((HenkinNameList.terms_at v 0 1 2 3 5).mpr dt) ((HenkinNameList.terms_at v 0 1 2 1 6).mpr nt)

/-- The ground predicate used at the product is generated from the accepted
target axiom. It retains the actual guard and both compiler substitutions. -/
def compilerArguments (g : GroundData (V).Domain) (parent : (V).Domain) : Fin 42 → (V).Domain :=
  Fin.lastCases parent (Fin.lastCases (g.params 33) g.params)

structure OpenedPoint (D : Type) where
  pair : D
  child : D
  condition : D
  pairName : D
  childName : D
  conditionName : D
  stage : D
  guardCode : D
  bodyCode : D

def ConjunctionAt (w z T width f j b n D S out : (V).Domain) :=
  ∀ x y, HenkinBinary.Head (M := M) 0 w x y n → (V).mem x n ∧ (V).mem y n ∧ ∃ forceLeft forceRight left right,
    CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      w z f j width x forceLeft ∧
    CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      w z f j width y forceRight ∧
    HenkinAssignment.Mixed (M := M) w D S width f z b forceLeft left ∧ HenkinAssignment.Mixed (M := M) w D S width f z b forceRight right ∧
    ((V).PairMember I b out T ↔
      (V).PairMember I b left T ∧ (V).PairMember I b right T)

private theorem conjunction_at {w z F H Z T X E R width f j b n forced D S out} (d : Data hM w z F H Z T X E R)
    (reach : Reached hM H b) (nw : (V).mem n w)
    (run : CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain w z f j width n forced)
    (mix : HenkinAssignment.Mixed (M := M) w D S width f z b forced out) : ConjunctionAt hM w z T width f j b n D S out := by
  intro x y hd
  obtain ⟨xn,yn,U,V',left,right,u,v,mx,my,atAnd⟩ := CheckerForcingConnectives.conjunction hM _ _ d.omega nw hd run mix
  exact ⟨xn,yn,U,V',left,right,u,v,mx,my,conjunction_truth hM d reach (HenkinMixedHeads.typed mx)
    (HenkinMixedHeads.typed my) (HenkinMixedHeads.typed mix) atAnd⟩

def LeafReading (w z E H T K B : (V).Domain) (g : GroundData (V).Domain)
    (parent sourceWidth sourceMatrix three conditionSlot rawGuard base D : (V).Domain) (p : OpenedPoint (V).Domain) :=
  let vals := CheckerGuardTruth.inputs g.params parent p.child p.condition p.pair
  let names := prefixNames (M := M) z (CheckerNamedOpening.NamedField (M := M) w base D) [p.childName,p.conditionName,p.pairName]
  CheckerGuardTruth.Query hM w z E H three rawGuard p.stage p.guardCode vals ∧
    (∀ child q, CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent child q p.pair →
      ((V).PairMember I p.stage p.guardCode T ↔ p.child = child ∧ p.condition = q ∧
        inGround hM g (appendValue q (appendValue parent (appendValue child g.params))) (atomicBody false))) ∧
    ∃ f j forced, HenkinAssignment.Num (M := M) 42 f ∧ HenkinAssignment.Num (M := M) 41 j ∧
      CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        w z f j sourceWidth sourceMatrix forced ∧
      ∃ boundTable freeTable, HenkinAssignment.Mixed (M := M) w boundTable freeTable sourceWidth f z p.stage forced p.bodyCode ∧
        CheckerNamedOpening.Column (M := M) w sourceWidth p.stage boundTable names ∧
        CheckerNamedOpening.Column (M := M) w f p.stage freeTable (CheckerRelocatedQuery.FreeNames (M := M) w sourceWidth j conditionSlot names) ∧
        CheckerGuardTruth.NamedTable hM w E p.stage freeTable (Fin.lastCases p.condition (fun i : Fin 41 => compilerArguments (M := M) g parent i.castSucc)) ∧
        (∀ value, HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant value) w sourceMatrix →
          ((V).PairMember I p.stage p.bodyCode T ↔ value = true)) ∧
        ConjunctionAt hM w z T sourceWidth f j p.stage sourceMatrix boundTable freeTable p.bodyCode

/-- Three updates of the original numerical assignment, followed by the
physical reading of this instance. The slots lie in the ambient omega. -/
def PointRows (w z E T : (V).Domain) (g : GroundData (V).Domain)
    (src sw n P Y original base D : (V).Domain) (p : OpenedPoint (V).Domain) :=
  (V).mem p.pair g.carrier → (V).mem p.child g.carrier → (V).mem p.condition P →
    ∃ one two pairState condState state,
      (V).SuccessorOf one src ∧ (V).SuccessorOf two one ∧ (V).SuccessorOf sw two ∧
      SetTheory.Internal.Senv_update_d I original src p.pair pairState ∧
      SetTheory.Internal.Senv_update_d I pairState one p.condition condState ∧
      SetTheory.Internal.Senv_update_d I condState two p.child state ∧
      (V).IsSetFunctionFromTo I state w g.carrier ∧
      CheckerBoundAssignment.Assigned hM w E sw state (prefixNames (M := M) z
        (CheckerNamedOpening.NamedField (M := M) w base D) [p.childName,p.conditionName,p.pairName]) ∧
      ∀ (eq : Bool) tx ty, CheckerAtomEvaluation.Head (M := M) eq w tx ty n →
        ((V).PairMember I p.stage p.bodyCode T ↔ (V).PairMember I state p.condition Y)

private theorem point_rows {w z F H Z T X E R K B ne src one two sw n parent three condSlot raw base D original nameSpace P order Y}
    {g : GroundData (V).Domain} (d : Data hM w z F H Z T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (space : (V).IsFunctionSpace I nameSpace w g.carrier)
    (conditions : ∀ p, (V).mem p P → (V).mem p g.carrier ∧ (V).PairMember I p (g.params 33) g.relation)
    (history : CheckerQuotient.MatrixHistory hM g w z sw n nameSpace P order Y) (typed : HenkinRebase.Typed (M := M) w sw z n)
    (nw : (V).mem src w) (s1 : (V).SuccessorOf one src) (s2 : (V).SuccessorOf two one) (s3 : (V).SuccessorOf sw two)
    (fn : (V).IsSetFunctionFromTo I original w g.carrier)
    (assigned : CheckerBoundAssignment.Assigned hM w E src original (CheckerNamedOpening.NamedField (M := M) w base D))
    (p : OpenedPoint (V).Domain) (ce : (V).PairMember I p.childName p.child E) (pe : (V).PairMember I p.conditionName p.condition E)
    (ae : (V).PairMember I p.pairName p.pair E) (leaf : LeafReading hM w z E H T K B g parent sw n three condSlot raw base D p) :
    PointRows hM w z E T g src sw n P Y original base D p := by
  intro aL xL inP
  have kp := ModelTransfer.project_models_iff.mp hM
  let env := w ::: src ::: one ::: two ::: Fin.elim0
  let obj := SourceInterpretation.zf hM env
  have omega : Source.Derives (SourceInterpretation.valuation (V).mem env) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ env 0).mpr d.omega)
  have step (i j : Fin 4) (iw : (V).mem (env i) w) (s : (V).SuccessorOf (env j) (env i)) : (V).mem (env j) w :=
    SourceInterpretation.read env (OmegaStructureAlgebra.successor_member 0 j i (ZFContext.arithmetic obj).base.extensionality omega
      (.hyp iw) (.hyp ((HenkinRebase.succ_at hM env j i).mpr s)))
  have ow := step 1 2 nw s1
  have tw := step 2 3 ow s2
  obtain ⟨pL,pc⟩ := conditions p.condition inP
  obtain ⟨u,au,uf⟩ := SetTheory.Internal.senv_update_exists_l I kp fn nw aL
  obtain ⟨v,av,vf⟩ := SetTheory.Internal.senv_update_exists_l I kp uf ow pL
  obtain ⟨s,as_,sf⟩ := SetTheory.Internal.senv_update_exists_l I kp vf tw xL
  have born {c x} (e : (V).PairMember I c x E) := ((d.names c).mp ((d.equality c x).mp e).1).1
  have pairAt := CheckerBoundAssignment.extend hM d.omega d.zero nw s1 (born ae) ae assigned au
  have condAt := CheckerBoundAssignment.extend hM d.omega d.zero ow s2 (born pe) pe pairAt av
  have childAt := CheckerBoundAssignment.extend hM d.omega d.zero tw s3 (born ce) ce condAt as_
  refine ⟨one,two,u,v,s,s1,s2,s3,au,av,as_,sf,childAt,?_⟩
  obtain ⟨guard,_,f,j,forced,nf,_,run,U,S,mix,col,_,background,_⟩ := leaf
  have args : (fun i : Fin 41 => compilerArguments (M := M) g parent i.castSucc) =
      appendValue (g.params 33) g.params := by
    funext i
    simp only [compilerArguments,appendValue,Fin.lastCases_castSucc]
  rw [args] at background
  intro eq tx ty hd
  exact CheckerForcingAgreement.atom hM d quot qf guard.1 zf pres ok history typed eq hd ⟨p.condition,pL⟩ inP pc
    nf run mix col background ((space s).mpr sf) sf childAt

/-- The guard and forced child are read after the same two named openings.
The original filter program identifies their unshifted source codes. -/
def OpenedFilter (w z E H T K B product base ar matrix scope guard body : (V).Domain) (first : List (Operation (V).Domain))
    (entries : (V).Domain → Prop) (reading : OpenedPoint (V).Domain → Prop) :=
  let v : Fin 7 → (V).Domain := w ::: z ::: ar ::: matrix ::: scope ::: guard ::: body ::: Fin.elim0
  let r := @HornBinderSyntax.old 7 11
  let x := @HornBinderSyntax.slot 7 11
  ∃ u : Fin 18 → (V).Domain, (∀ i, u (r i) = v i) ∧
    Source.Formula.Realize (V).mem u (ForcingSeparationPoint.FilterWitness.program (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) x) ∧
    ∃ pr ps pop C cr cs cop, AtName hM w z E base ps pr product first pop ∧
      (V).mem C K ∧ entries C ∧ AtName hM w z E ps cs cr C pop cop ∧ ∀ a, (V).mem a K →
    ∃ rep b q ops, AtName hM w z E cs b rep a cop ops ∧ Reached hM H b ∧
      HenkinRebase.Typed (M := M) w z b q ∧ CheckerPointOpening.run hM w ops matrix q ∧
      Applied (M := M) w z base first [rep,cr,pr] b matrix q ∧
    (∀ condition child, (V).mem condition K → (V).mem child K → ∃ stage guardAt forceAt,
      reading ⟨a,child,condition,rep,child,condition,stage,guardAt,forceAt⟩ ∧
      ((V).PairMember I a product B → (V).PairMember I stage guardAt T →
        (V).PairMember I stage forceAt T → (V).PairMember I a C B)) ∧
    ((V).PairMember I a C B ↔ (V).PairMember I a product B ∧ ∃ condition child cName aName cStage aStage cQuery aQuery cOps aOps guardAt forceAt,
      (V).mem condition K ∧ (V).mem child K ∧ AtName hM w z E b cStage cName condition ops cOps ∧
      AtName hM w z E cStage aStage aName child cOps aOps ∧ Reached hM H cStage ∧ Reached hM H aStage ∧
      NamedInstance hM false w z b q cStage cName cQuery ∧ NamedInstance hM false w z cStage cQuery aStage aName aQuery ∧
      HenkinBinary.Head (M := M) 0 w guardAt forceAt aQuery ∧
      CheckerPointOpening.run hM w aOps (u (x 2)) guardAt ∧ CheckerPointOpening.run hM w aOps (u (x 3)) forceAt ∧
      reading ⟨a,child,condition,rep,aName,cName,aStage,guardAt,forceAt⟩ ∧
      (V).PairMember I aStage guardAt T ∧ (V).PairMember I aStage forceAt T)

private theorem open_filter {w z F H P T X E R K B product base ar scope guard body first xs} {entries : (V).Domain → Prop}
    {reading : OpenedPoint (V).Domain → Prop}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (points : FilterAt hM w z E H T K B base product first xs)
    (checked : ∀ C, (∀ a, (V).mem a K → (V).PairMember I a C B → (V).PairMember I a product B) → entries C)
    (shape : ∃ n D nil s, first = [.mixed D nil n z z base] ∧ (V).SuccessorOf s n ∧ (V).SuccessorOf ar s)
    (read : ∀ p : OpenedPoint (V).Domain, Reached hM H p.stage → (V).mem p.child K → (V).mem p.condition K →
      (V).PairMember I p.childName p.child E → (V).PairMember I p.conditionName p.condition E → (V).PairMember I p.pairName p.pair E →
      SourceQuery (M := M) w z base first [p.childName,p.conditionName,p.pairName] scope p.stage guard p.guardCode →
      SourceQuery (M := M) w z base first [p.childName,p.conditionName,p.pairName] scope p.stage body p.bodyCode → reading p)
    (program : CheckerSeparationCompiler.Program (M := M) w z ar (xs 0) scope guard body) :
    OpenedFilter hM w z E H T K B product base ar (xs 0) scope guard body first entries reading := by
  let r := @HornBinderSyntax.old 7 11
  let x := @HornBinderSyntax.slot 7 11
  obtain ⟨u,keep,instructions⟩ := CheckerAtomReading.unpack 11 program
  obtain ⟨pr,ps,pop,C,cr,cs,cop,atP,inK,atSet,atElem⟩ := points
  have coords := checked C (fun a ha hit => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,membership⟩ := atElem a ha
    exact (membership.mp hit).1)
  refine ⟨u,keep,instructions,pr,ps,pop,C,cr,cs,cop,atP,inK,coords,atSet,?_⟩
  have hw : u (r 0) = w := keep 0
  have hz : u (r 1) = z := keep 1
  have har : u (r 2) = ar := keep 2
  have hm : u (r 3) = xs 0 := keep 3
  have hsc : u (r 4) = scope := keep 4
  have hg : u (r 5) = guard := keep 5
  have hb : u (r 6) = body := keep 6
  have project (force : Bool) {child cond pair set prod stage out}
      (q : Applied (M := M) w z base first [child,cond,pair,set,prod] stage (u (x (if force then 3 else 2))) out) :
      SourceQuery (M := M) w z base first [child,cond,pair] scope stage (if force then body else guard) out := by
    have result := projected_query hM u (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) x force
      (hw.symm ▸ d.omega) instructions (by simpa only [hz,har] using shape)
      (by simpa only [hw,hz] using q)
    rw [hw,hz,hsc] at result
    cases force
    · change SourceQuery (M := M) w z base first [child,cond,pair] scope stage (u (r 5)) out at result
      exact hg ▸ result
    · change SourceQuery (M := M) w z base first [child,cond,pair] scope stage (u (r 6)) out at result
      exact hb ▸ result
  have outer := (HenkinExistential.head_at u (r 0) (x 0) (r 3)).mp instructions.1.1
  have inner := (HenkinExistential.head_at u (r 0) (x 1) (x 0)).mp instructions.1.2.1
  have both := (HenkinBinary.head_at u 0 (r 0) (x 2) (x 3) (x 1)).mp instructions.1.2.2
  rw [hw,hm] at outer
  rw [hw] at inner both
  intro a ha
  obtain ⟨rep,b,ops,_,_,q,atPair,reached,typed,path,matrixQuery,_,_,_,membership⟩ := atElem a ha
  have leaves {child condition childName conditionName cStage stage cq aq aOps}
      (hc : (V).mem condition K) (hx : (V).mem child K) (rs : Reached hM H stage)
      (ce : (V).PairMember I conditionName condition E) (xe : (V).PairMember I childName child E)
      (ci : NamedInstance hM false w z b q cStage conditionName cq)
      (ai : NamedInstance hM false w z cStage cq stage childName aq)
      (pa : CheckerPointOpening.run hM w aOps (u (x 1)) aq) :
      ∃ g f, HenkinBinary.Head (M := M) 0 w g f aq ∧
        CheckerPointOpening.run hM w aOps (u (x 2)) g ∧ CheckerPointOpening.run hM w aOps (u (x 3)) f ∧
        reading ⟨a,child,condition,rep,childName,conditionName,stage,g,f⟩ := by
    obtain ⟨g,f,head,gp,fp⟩ := CheckerPointOpening.binary hM 0 d.omega d.zero both aOps pa
    have cqDirect := apply_binder hM false d.omega d.zero outer matrixQuery ci
    have aqDirect := apply_binder hM false d.omega d.zero inner cqDirect ai
    obtain ⟨guardDirect,forceDirect⟩ := apply_binary hM 0 d.omega both head aqDirect
    exact ⟨g,f,head,gp,fp,read _ rs hx hc xe ce atPair.1 (project false guardDirect) (project true forceDirect)⟩
  refine ⟨rep,b,q,ops,atPair,reached,typed,path,matrixQuery,?_,membership.trans (and_congr_right (fun _ => ?_))⟩
  · intro condition child hc hx
    obtain ⟨cStage,cq,cOps,rc,ci,atC,pc⟩ := open_at_element hM false d quot reached outer path typed hc
    obtain ⟨stage,aq,aOps,rs,ai,atA,pa⟩ := open_at_element hM false d quot rc inner pc ci.1 hx
    obtain ⟨g,f,head,_,_,interpreted⟩ := leaves hc hx rs atC.1 atA.1 ci ai pa
    refine ⟨stage,g,f,interpreted,?_⟩
    intro inProd guardHit bodyHit
    obtain ⟨tg,tf⟩ := binary_types hM 0 d.omega head ai.1
    have hit := (conjunction_truth hM d rs tg tf ai.1 head).mpr ⟨guardHit,bodyHit⟩
    exact membership.mpr ⟨inProd,close_exists hM d qf reached rc typed atC.1 ci (close_exists hM d qf rc rs ci.1 atA.1 ai hit)⟩
  apply Iff.symm
  constructor
  · rintro ⟨condition,child,cr,ar',cs,stage,cq,aq,cOps,aOps,g,f,_,_,atC,atA,rc,rs,ci,ai,head,_,_,_,hg,hf⟩
    obtain ⟨tg,tf⟩ := binary_types hM 0 d.omega head ai.1
    have ha := (conjunction_truth hM d rs tg tf ai.1 head).mpr ⟨hg,hf⟩
    exact close_exists hM d qf reached rc typed atC.1 ci (close_exists hM d qf rc rs ci.1 atA.1 ai ha)
  intro hit
  obtain ⟨condition,cr,cs,cq,cOps,_,hc,rc,tc,hitC,ci,atC,pc⟩ :=
    open_binder hM false (wanted := z) d quot qf reached outer ops path typed hit (by simp)
  obtain ⟨child,ar',stage,aq,aOps,_,ha,rs,ta,hitA,ai,atA,pa⟩ :=
    open_binder hM false (wanted := z) d quot qf rc inner cOps pc tc hitC (by simp)
  obtain ⟨g,f,head,gp,fp,interpreted⟩ := leaves hc ha rs atC.1 atA.1 ci ai pa
  obtain ⟨tg,tf⟩ := binary_types hM 0 d.omega head ta
  exact ⟨condition,child,cr,ar',cs,stage,cq,aq,cOps,aOps,g,f,hc,ha,atC,atA,rc,rs,ci,ai,head,gp,fp,interpreted,
    (conjunction_truth hM d rs tg tf ta head).mp hitA⟩

/-- The schema's actual child update, compact bound table and condition
column. The checked body and the compact computation have the same output. -/
def CompactPoint (w z E T : (V).Domain) (g : GroundData (V).Domain)
    (src lo matrix f j k forced relative P Y original base D : (V).Domain) (p : OpenedPoint (V).Domain) :=
  let names := CheckerNamedOpening.push (M := M) z p.childName (CheckerNamedOpening.NamedField (M := M) w base D)
  (V).mem p.child g.carrier → (V).mem p.condition P →
    ∃ bound free state, HenkinAssignment.Mixed (M := M) w bound free lo f z p.stage forced p.bodyCode ∧
      CheckerNamedOpening.Column (M := M) w lo p.stage bound names ∧
      CheckerGuardTruth.NamedTable hM w E p.stage free (appendValue p.condition (appendValue (g.params 33) g.params)) ∧
      SetTheory.Internal.Senv_update_d I original src p.child state ∧
      (V).IsSetFunctionFromTo I state w g.carrier ∧ CheckerBoundAssignment.Assigned hM w E lo state names ∧
      (CheckerGuardAssignment.Aligned (M := M) w f j k free ∧ CheckerGuardColumns.ConditionAt hM w z f p.stage free T ∧ ∃ other,
        HenkinAssignment.Mixed (M := M) w bound free lo f z p.stage relative other ∧
        ((∀ i, (V).mem i lo → ∀ x, (V).PairMember I i x state → isHS hM g x) →
          ((V).PairMember I p.stage p.bodyCode T ↔ (V).PairMember I p.stage other T))) ∧
      (∀ (eq : Bool) left right, CheckerAtomEvaluation.Head (M := M) eq w left right matrix →
        ((V).PairMember I p.stage p.bodyCode T ↔ (V).PairMember I state p.condition Y)) ∧
      (Eventually I w original (g.params 1) → (∀ i x, (V).PairMember I i x original → isHS hM g x) → isHS hM g p.child →
        ((V).PairMember I p.stage p.bodyCode T ↔ (V).PairMember I state p.condition Y))

/-- A single set selected by the checked ground scheme. Both uses of the
existential in its filter are retained. A test of the physical body applies
to its actual openings, including the opening at prescribed coordinates. -/
theorem opened_pair_equation {w z E H T K B product base ar root scope guard body first}
    {g : GroundData (V).Domain} {parent} {entries : (V).Domain → Prop} {reading : OpenedPoint (V).Domain → Prop}
    (opened : OpenedFilter hM w z E H T K B product base ar root scope guard body first entries reading)
    (guardAt : ∀ u, reading u → ∀ x p, CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent x p u.pair →
      ((V).PairMember I u.stage u.guardCode T ↔ u.child = x ∧ u.condition = p ∧ RawAtom hM g false x parent p)) :
    ∃ C, (V).mem C K ∧ entries C ∧
      ∀ a x p, (V).mem a K → (V).mem x K → (V).mem p K →
        CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent x p a →
        ∀ test : Prop, (∀ u : OpenedPoint (V).Domain, u.pair = a → u.child = x → u.condition = p → reading u →
          ((V).PairMember I u.stage u.bodyCode T ↔ test)) →
        ((V).PairMember I a C B ↔ (V).PairMember I a product B ∧ RawAtom hM g false x parent p ∧ test) := by
  obtain ⟨_,_,_,_,_,_,C,_,_,_,_,inK,onSet,_,points⟩ := opened
  refine ⟨C,inK,onSet,?_⟩
  intro a x p ak xk pk guardRead test agree
  obtain ⟨rep,_,_,_,_,_,_,_,_,prescribe,mem⟩ := points a ak
  constructor
  · intro hit
    obtain ⟨onProduct,q,y,cName,aName,_,stage,_,_,_,_,guardCode,bodyCode,_,_,_,_,_,_,_,_,_,_,_,row,positive,yes⟩ := mem.mp hit
    let u : OpenedPoint (V).Domain := ⟨a,y,q,rep,aName,cName,stage,guardCode,bodyCode⟩
    obtain ⟨child,condition,atParent⟩ := (guardAt u row x p guardRead).mp positive
    exact ⟨onProduct,atParent,(agree u rfl child condition row).mp yes⟩
  · rintro ⟨onProduct,atParent,yes⟩
    obtain ⟨stage,gc,bc,row,select⟩ := prescribe p x pk xk
    let u : OpenedPoint (V).Domain := ⟨a,x,p,rep,x,p,stage,gc,bc⟩
    exact select onProduct ((guardAt u row x p guardRead).mpr ⟨rfl,rfl,atParent⟩)
      ((agree u rfl rfl rfl row).mpr yes)

def PairTests (w T K B : (V).Domain) (g : GroundData (V).Domain)
    (parent product count matrix P Y original C : (V).Domain) (reading : OpenedPoint (V).Domain → Prop) :=
    ∀ a x p, (V).mem a K → (V).mem x K → (V).mem p K → CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent x p a →
      let outcome := fun test : Prop => (V).PairMember I a C B ↔ (V).PairMember I a product B ∧ RawAtom hM g false x parent p ∧ test
      (∀ test : Prop, (∀ u : OpenedPoint (V).Domain, u.pair = a → u.child = x → u.condition = p → reading u →
        ((V).PairMember I u.stage u.bodyCode T ↔ test)) → outcome test) ∧
      ((V).mem x g.carrier → (V).mem p P → ∀ (eq : Bool) left right, CheckerAtomEvaluation.Head (M := M) eq w left right matrix →
        outcome (∃ state, SetTheory.Internal.Senv_update_d I original count x state ∧ (V).PairMember I state p Y)) ∧
      ((V).mem x g.carrier → (V).mem p P → Eventually I w original (g.params 1) →
        (∀ i v, (V).PairMember I i v original → isHS hM g v) → isHS hM g x →
        outcome (∃ state, SetTheory.Internal.Senv_update_d I original count x state ∧ (V).PairMember I state p Y))

def SelectedPairs (w T K B : (V).Domain) (g : GroundData (V).Domain)
    (parent product count matrix P Y original : (V).Domain) (reading : OpenedPoint (V).Domain → Prop) (qualifies : (V).Domain → Prop) :=
  ∃ C, (V).mem C K ∧ CheckerFilterEntries.Entries hM K B g parent C ∧
    PairTests hM w T K B g parent product count matrix P Y original C reading ∧ qualifies C

private theorem checked_pair_tests {w z E H T K B product base ar root scope guard body first}
    {g : GroundData (V).Domain} {parent count lo matrix f j k forced relative P Y original D} {reading : OpenedPoint (V).Domain → Prop}
    (opened : OpenedFilter hM w z E H T K B product base ar root scope guard body first (CheckerFilterEntries.Entries hM K B g parent) reading)
    (guardAt : ∀ u, reading u → ∀ x p, CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent x p u.pair →
      ((V).PairMember I u.stage u.guardCode T ↔ u.child = x ∧ u.condition = p ∧ RawAtom hM g false x parent p))
    (compactAt : ∀ u, reading u → CompactPoint hM w z E T g count lo matrix f j k forced relative P Y original base D u) :
    SelectedPairs hM w T K B g parent product count matrix P Y original reading (fun _ => True) := by
  obtain ⟨C,inK,entries,law⟩ := opened_pair_equation hM opened guardAt
  refine ⟨C,inK,entries,?_,trivial⟩
  intro a x p ak xk pk guardRead
  have read := law a x p ak xk pk guardRead
  let stamp := fun u : OpenedPoint (V).Domain => (V).PairMember I u.stage u.bodyCode T
  let test := ∃ state, SetTheory.Internal.Senv_update_d I original count x state ∧ (V).PairMember I state p Y
  have applyPoint {u : OpenedPoint (V).Domain} {state} (upd : SetTheory.Internal.Senv_update_d I original count x state)
      (atRow : stamp u ↔ (V).PairMember I state p Y) : stamp u ↔ test := by
    refine atRow.trans ⟨fun hit => ⟨state,upd,hit⟩,?_⟩
    rintro ⟨other,otherUpdate,hit⟩
    have same := SetTheory.Internal.senv_update_unique_l I (ModelTransfer.extensionality hM) upd otherUpdate
    exact same.symm ▸ hit
  refine ⟨read,?_,?_⟩
  · intro ground condition eq left right head
    apply read
    intro u _ child cond row
    obtain ⟨_,_,state,_,_,_,upd,_,_,_,atom,_⟩ := compactAt u row (child.symm ▸ ground) (cond.symm ▸ condition)
    exact applyPoint (child ▸ upd) (cond ▸ atom eq left right head)
  · intro ground condition tail params childHS
    apply read
    intro u _ child cond row
    obtain ⟨_,_,state,_,_,_,upd,_,_,_,_,allRows⟩ := compactAt u row (child.symm ▸ ground) (cond.symm ▸ condition)
    exact applyPoint (child ▸ upd) (cond ▸ allRows tail params (child.symm ▸ childHS))

def AtomicFilter (g : GroundData (V).Domain) (w matrix original C : (V).Domain) :=
  ∀ (eq : Bool) x y, CheckerAtomEvaluation.Head (M := M) eq w x y matrix →
    (∀ j a, (V).PairMember I j a original → isHS hM g a) → (V).mem C g.carrier ∧ isHS hM g C

/-- The point equation read at the two coordinates of a ground pair. Once
the selected set is in the Jensen ground, this is its actual name graph. -/
private def GroundFilterAt (g : GroundData (V).Domain) (w P Y f i parent C : (V).Domain) :=
  ∀ hp : (V).mem parent g.carrier, ∀ hc : (V).mem C g.carrier, Eventually I w f (g.params 1) →
    (∀ j x, (V).PairMember I j x f → isHS hM g x) →
    let N := codedGround hM g ⟨parent,hp⟩
    isHS hM g C ∧ ∀ x p : N.Carrier .set, (V).mem p.val P →
      (PureKuratowski.PairMember N x p ⟨C,hc⟩ ↔ (∃ old, PureKuratowski.PairMember N x old ⟨parent,hp⟩) ∧
        RawAtom hM g false x.val parent p.val ∧
        ∃ u, SetTheory.Internal.Senv_update_d I f i x.val u ∧ (V).PairMember I u p.val Y)

private theorem selected_ground_graph {w T K B ne count matrix P R E Y f reading C} {g : GroundData (V).Domain}
    (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (parent prod : {x // (V).mem x g.carrier}) (parentHS : isHS hM g parent.val)
    (ground : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters g ok)) (pos : Poset hM g P R)
    (ow : (V).IsOmega w) (sw : (V).mem count w) (space : (V).IsFunctionSpace I E w g.carrier)
    {z lo} (hist : CheckerQuotient.MatrixHistory hM g w z lo matrix E P R Y)
    (fn : (V).IsSetFunctionFromTo I f w g.carrier) (cover : CheckerFilterEntries.Covers hM g parent prod)
    (entries : CheckerFilterEntries.Entries hM K B g parent.val C)
    (points : PairTests hM w T K B g parent.val prod.val count matrix P Y f C reading) :
    GroundFilterAt hM g w P Y f count parent.val C := by
  intro _ inside tail names
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let ps := groundParameters g ok
  let chosen : N.Carrier .set := ⟨C,inside⟩
  let parentAt := CodedConstructibleGround.inParent hM pres
  have admitted (x : N.Carrier .set) := (hs_correct hM g ok x).trans
    (ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho 34 35 x)
  obtain ⟨_,_,members,name⟩ := entries
  have equation (x p : N.Carrier .set) (hp : (V).mem p.val P) :
      PureKuratowski.PairMember N x p chosen ↔ (∃ old, PureKuratowski.PairMember N x old parent) ∧
      RawAtom hM g false x.val parent.val p.val ∧ ∃ u, SetTheory.Internal.Senv_update_d I f count x.val u ∧ (V).PairMember I u p.val Y := by
    have cond := ((pos.1 p.val).mp hp).2
    have law (a : N.Carrier .set) (gd : CheckerFilterEntries.GuardAt (K := K) (B := B) hM g parent.val x.val p.val a.val)
        (sx : isHS hM g x.val) := (points a.val x.val p.val (parentAt a).property (parentAt x).property (parentAt p).property gd).2.2
      x.property hp tail names sx
    constructor
    · rintro ⟨a,code,hit⟩
      have member := ((pres.2 a.val C).mp hit).2.2
      obtain ⟨_,y,q,old,coded,_,prior,sy,hguard⟩ := members a.val (parentAt a).property member
      obtain ⟨eqX,eqP⟩ := PureKuratowski.code_injective code coded
      subst y
      subst q
      exact ⟨⟨old,prior⟩,((law a hguard sy).mp member).2⟩
    · rintro ⟨⟨old,prior⟩,atom,row⟩
      obtain ⟨a,code⟩ := KuratowskiZF.exists_code ground x p
      have sx := (admitted x).mpr (ForcingHS.child ((admitted parent).mp parentHS) prior)
      have gd := CheckerFilterEntries.guard_at_pair hM parentZF pres ok parent x p a old code cond prior
      have covered := ((pres.2 a.val prod.val).mp (cover a x p old code cond prior)).2.2
      exact ⟨a,code,(pres.2 a.val C).mpr ⟨a.property,inside,(law a gd sx).mpr ⟨covered,atom,row⟩⟩⟩
  exact ⟨CheckerRowSymmetry.hereditary hM ok parent chosen ground core ow sw pos space hist fn tail names parentHS
    (name inside) equation,equation⟩

private theorem qualify_pair_tests {w z T K B ne count lo matrix P R space Y original reading}
    {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (parent product : {u // (V).mem u g.carrier}) (hs : isHS hM g parent.val)
    (ground : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters g ok)) (pos : Poset hM g P R)
    (cover : CheckerFilterEntries.Covers hM g parent product)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem count w)
    (hist : CheckerQuotient.MatrixHistory hM g w z lo matrix space P R Y) (ns : (V).IsFunctionSpace I space w g.carrier)
    (fn : (V).IsSetFunctionFromTo I original w g.carrier)
    (selected : SelectedPairs hM w T K B g parent.val product.val count matrix P Y original reading (fun _ => True)) :
    SelectedPairs hM w T K B g parent.val product.val count matrix P Y original reading (fun C =>
      AtomicFilter hM g w matrix original C ∧ GroundFilterAt hM g w P Y original count parent.val C) := by
  obtain ⟨C,inK,entries,points,_⟩ := selected
  refine ⟨C,inK,entries,points,?_,selected_ground_graph hM ok zf pres parent product hs ground core pos
    (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow) nw ns hist fn cover entries points⟩
  intro eq tx ty head names
  obtain ⟨name,sym,edges⟩ := CheckerForcingAgreement.atom_name hM ok parent hs ground core pos ow hist ns fn names nw eq head
  let test := fun x p => RawAtom hM g false x parent.val p ∧
    ∃ state, SetTheory.Internal.Senv_update_d I original count x state ∧ (V).PairMember I state p Y
  have same := CheckerFilterEntries.identify_name hM ok zf pres parent product name ground cover sym inK entries test
    (fun x p pc => edges x p ((pos.1 p.val).mpr ⟨p.property,pc⟩)) (fun a x p pc guard =>
      ((points a.val x.val p.val (((pres.1 _).mp a.property).1) (((pres.1 _).mp x.property).1) (((pres.1 _).mp p.property).1) guard).2.1
        x.property ((pos.1 p.val).mpr ⟨p.property,pc⟩) eq tx ty head))
  exact same.symm ▸ And.intro name.property sym

def TargetFilters (w z E H T K B : (V).Domain) (g : GroundData (V).Domain) (P R c nameSpace classSpace parent product : (V).Domain) :=
  ∀ cert n, CheckerSeparationCompiler.Entry (M := M) w cert n →
    ∃ sourceCount sourceWidth sourceMatrix count width pred nodes Y,
      CheckerSeparationCompiler.Generated (M := M) ForcingTargetTheory.constructibleOrder
        ForcingTargetTheory.constructibleNameDomain w z cert n sourceCount sourceWidth sourceMatrix count width pred nodes ∧
      CheckerQuotient.MatrixHistory hM g w z sourceWidth sourceMatrix nameSpace P R Y ∧
      rowAgrees hM g w z sourceWidth sourceMatrix c nameSpace classSpace Y ∧
      CheckerRowDensity.Conditions hM P R nameSpace Y ∧
      CheckerGuardTruth.GuardQueries hM w z E H T K B g parent (nodes 4) (nodes 6) ∧
    ∃ fLen jCond wide lo raw matrix forced graph compactY k relative,
      (V).SuccessorOf lo sourceCount ∧
      CheckerCompactSchema.Instance (M := M) w z fLen jCond sourceCount lo sourceWidth raw sourceMatrix wide matrix forced graph ∧
      HenkinAssignment.Num (M := M) 40 k ∧ CheckerCompactSchema.Compared (M := M) w z lo fLen jCond k matrix forced relative ∧
      CheckerQuotient.MatrixHistory hM g w z lo matrix nameSpace P R compactY ∧
      rowAgrees hM g w z lo matrix c nameSpace classSpace compactY ∧
    ∀ src, (V).IsSetFunctionFromTo I src w g.carrier →
      ((∀ i, (V).mem i sourceCount → ∀ x, (V).PairMember I i x src → isHS hM g x) →
        ∃ ok : ∀ i, (V).mem (g.params i) g.carrier, ∃ hp : (V).mem parent g.carrier,
          ConstructibleAssignmentBound.CommonSupport hM g ok ⟨parent,hp⟩ sourceCount src) ∧
      ∃ f, (V).IsSetFunctionFromTo I f w g.carrier ∧
        (∀ i, (V).mem i sourceCount → ∀ a, (V).PairMember I i a f ↔ (V).PairMember I i a src) ∧
        (∀ j : Fin 42, ∃ number i, HenkinAssignment.Num (M := M) j.val number ∧ HenkinIndex.Sum (M := M) w sourceCount number i ∧
          (V).mem i count ∧ (V).PairMember I i (compilerArguments (M := M) g parent j) f) ∧
      ∃ original, (V).IsSetFunctionFromTo I original w g.carrier ∧
        (∀ i, (V).mem i sourceCount → ∀ j, HenkinIndex.Index (M := M) w i sourceCount j →
          ∀ a, (V).PairMember I i a original ↔ (V).PairMember I j a src) ∧
        (∀ i, (V).mem i w → ¬ (V).mem i sourceCount → ∀ a, (V).PairMember I i a original ↔ (V).PairMember I i a src) ∧
        (∃ hp : (V).mem parent g.carrier, let N := codedGround hM g ⟨parent,hp⟩
          ∃ (W len tab : N.Carrier .set) (index : (V).Domain), (Project.FirstOrderSemantics.reduct N).IsOmega W ∧
            ConstructibleAssignmentCode.Index hM w g.carrier g.relation W.val index ∧ (V).PairMember I sourceCount len.val index ∧
            PureKuratowski.IsRelation N tab ∧ (∀ j x : N.Carrier .set, PureKuratowski.PairMember N j x tab ↔
              ∃ i, (V).mem i sourceCount ∧ (V).PairMember I i j.val index ∧ (V).PairMember I i x.val original) ∧
            (ProgramRequests.Eventually I w original (g.params 1) →
              ∃ zfL : FirstOrder.Theory.Models N nativeZF, ∃ S table : N.Carrier .set,
                (Project.FirstOrderSemantics.reduct N).IsSetFunctionFromTo (KuratowskiZF.interpretation zfL) table W S ∧
                ConstructibleAssignmentCode.Tracks hM (R := g.relation) (ne := ⟨parent,hp⟩) w index original table)) ∧
      ∃ b D nil s₁ s₂ s₃,
        let v : Fin 11 → (V).Domain := w ::: z ::: b ::: count ::: pred ::: D ::: nil ::: width ::: s₁ ::: s₂ ::: s₃ ::: Fin.elim0
        Reached hM H b ∧ HenkinNameList.Terms (M := M) w z b count D ∧
        (∀ i, (V).mem i count → ∀ t, HenkinNameList.Field (M := M) w D i t ↔
          ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t) ∧
        ∃ e : Fin 17 → (V).Domain, (∀ i, e (HornBinderSyntax.old 6 i) = v i) ∧
          Source.Formula.Realize (V).mem e (CheckerGroundInstance.fields (slots.map (HornBinderSyntax.old 6)) (HornBinderSyntax.slot 6)) ∧
          let reading := fun p => LeafReading hM w z E H T K B g parent sourceWidth sourceMatrix (nodes 4) (nodes 5) (nodes 6) b D p ∧
            PointRows hM w z E T g sourceCount sourceWidth sourceMatrix P Y original b D p ∧
            CompactPoint hM w z E T g sourceCount lo matrix fLen jCond k forced relative P compactY original b D p
          OpenedFilter hM w z E H T K B product b s₁ (e (HornBinderSyntax.slot 6 2)) (nodes 3) (nodes 7) (nodes 8)
            [.mixed D nil count z z b] (CheckerFilterEntries.Entries hM K B g parent) reading ∧
          SelectedPairs hM w T K B g parent product sourceCount matrix P compactY original reading (fun C =>
            AtomicFilter hM g w matrix original C ∧ GroundFilterAt hM g w P compactY original sourceCount parent C)

private theorem target_filters {conditions order w z E H T K B ne c nameSpace classSpace parent product} {g : GroundData (V).Domain} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ a, ¬ (V).mem a z) (params : ∀ i, (V).mem (g.params i) g.carrier) (hp : (V).mem parent g.carrier)
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (poset : Poset hM g conditions order)
    (space : (V).IsFunctionSpace I nameSpace w g.carrier)
    (inK : ∀ a, (V).mem a g.carrier → (V).mem a K)
    (zfL : FirstOrder.Theory.Models (codedGround hM g ⟨parent,hp⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zfL (groundParameters g params)) (parentHS : isHS hM g parent)
    (prodL : (V).mem product g.carrier) (productCover : CheckerFilterEntries.Covers hM g ⟨parent,hp⟩ ⟨product,prodL⟩)
    (checked : ∀ C, (∀ a, (V).mem a K → (V).PairMember I a C B → (V).PairMember I a product B) →
      CheckerFilterEntries.Entries hM K B g parent C)
    {F P X R} (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) {base seed} (initial : (V).PairMember I z base H)
    (label : HenkinTrajectory.Label (M := M) base z z seed)
    (rows : ∀ width n, HenkinRebase.Typed (M := M) w width z n →
      ∃ Y, CheckerQuotient.MatrixHistory hM g w z width n nameSpace conditions order Y ∧ rowAgrees hM g w z width n c nameSpace classSpace Y)
    {pairs} (comparison : ∀ f j, HenkinAssignment.Num (M := M) 42 f → HenkinAssignment.Num (M := M) 41 j →
      ComparisonModel hM ⟨g,w,z,E,H,T,conditions,order,nameSpace,pairs,f,j⟩)
    (assigned : AssignedFilters hM w z E H T K B g.carrier product) :
    TargetFilters hM w z E H T K B g conditions order c nameSpace classSpace parent product := by
  intro cert n entry
  obtain ⟨sourceCount,sourceWidth,sourceMatrix,count,width,pred,nodes,origin,sourceTy,layout,sourceNat,F,nw,succ,typed⟩ := CheckerSeparationCompiler.read hM
    ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain ow ez entry
  obtain ⟨fWidth,num,sum⟩ := F
  obtain ⟨Y,history,agreement⟩ := rows sourceWidth sourceMatrix sourceTy
  have guardLaw := CheckerGuardTruth.at_pair hM d quot qf initial label g parent origin
  obtain ⟨lenArg,jArg,forced,srcOne,srcTwo,n42,n41,nOne,s1,s2,s3,bodyOrigin,guardMove,bodyMove⟩ := CheckerRelocatedQuery.generated hM origin
  obtain ⟨lo,raw,matrix,compact,graph,nextLo,compactInstance⟩ := CheckerCompactSchema.from_generated hM ow ez origin n42 n41 bodyOrigin
  obtain ⟨compactY,compactHistory,compactAgreement⟩ := rows lo matrix compactInstance.2.1
  obtain ⟨k,relative,nk,compared⟩ := CheckerCompactSchema.compare_source hM ow ez n42 n41 compactInstance.2.1 compactInstance.2.2.1
  have n3 := (CheckerGuardTruth.generated_source origin).1
  have uniformRows := CheckerRowDensity.matrix hM (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow)
    params zfL core poset space history
  refine ⟨sourceCount,sourceWidth,sourceMatrix,count,width,pred,nodes,Y,origin,history,agreement,uniformRows,guardLaw,
    lenArg,jArg,forced,lo,raw,matrix,compact,graph,compactY,k,relative,nextLo,compactInstance,nk,compared,compactHistory,compactAgreement,?_⟩
  intro src source
  refine ⟨fun names => ⟨params,hp,ConstructibleAssignmentBound.common_support hM g params ⟨parent,hp⟩ zfL core
    (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow) sourceNat source parentHS names⟩,?_⟩
  have inside : ∀ j, (V).mem (compilerArguments (M := M) g parent j) g.carrier := by
    intro j
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) j
    · simpa only [compilerArguments,Fin.lastCases_last] using hp
    · simpa only [compilerArguments,Fin.lastCases_castSucc,Fin.lastCases_last] using params 33
    · simpa only [compilerArguments,Fin.lastCases_castSucc] using params k
  obtain ⟨f,len,bound,fn,lenNum,lenNat,length,_,cover,agrees,suffix⟩ := ForcingFilterParameters.append hM ow sourceNat source 42 _ inside
  let u := w ::: sourceCount ::: len ::: fWidth ::: bound ::: count ::: Fin.elim0
  have sameLen : len = fWidth := SourceInterpretation.read u (SyntaxNumerals.unique (SourceInterpretation.zf hM u) 42 2 3
    (.hyp ((HenkinAssignment.num_at u 42 2).mpr lenNum)) (.hyp ((HenkinAssignment.num_at u 42 3).mpr num)))
  subst fWidth
  have sameCount : bound = count := SourceInterpretation.read u (ZFArithmetic.add_unique (SourceInterpretation.zf hM u) 0 1 2 4 5
    (.hyp ((ConstructibleParameters.omega_at _ u 0).mpr ow)) (.hyp lenNat)
    (.hyp ((HenkinIndex.sum_at u 0 1 2 4).mpr length)) (.hyp ((HenkinIndex.sum_at u 0 1 2 5).mpr sum)))
  subst bound
  obtain ⟨original,originalFn,flipped,outside⟩ := CheckerBoundAssignment.reverse hM ow sourceNat source
  refine ⟨f,fn,agrees,suffix,original,originalFn,flipped,outside,?_,?_⟩
  · let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
    obtain ⟨W,omegaL⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp zfL)
    obtain ⟨index,cut⟩ := ConstructibleAssignmentCode.index_exists hM hw hp zfL W omegaL
    obtain ⟨len,tab,atLen,seq,actual⟩ := ConstructibleAssignmentCode.ordered_table hM hw hp zfL originalFn sourceNat W omegaL cut
    exact ⟨hp,W,len,tab,index,omegaL,cut,atLen,seq.2.1.1,actual,fun tail =>
      ⟨zfL,ConstructibleAssignmentCode.padded_table hM hw (params 1) zfL originalFn tail W omegaL cut⟩⟩
  obtain ⟨_,b,D,nil,s₀,s₁,s₂,s₃,same,next,_,_,reach,terms,_,fields,read⟩ := assigned f fn count nw
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have supplied : CheckerBoundAssignment.Assigned hM w E sourceCount original (CheckerNamedOpening.NamedField (M := M) w b D) := CheckerBoundAssignment.initial hM d quot sourceNat cover inK fn (r := original) (fun i hi j idx x atI =>
    (agrees j (HenkinIndex.bound hM ow ((hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive sourceCount sourceNat i hi) idx) x).mpr ((flipped i hi j idx x).mp atI)) fields
  have eq := (ModelTransfer.extensionality hM).eq_of_same_members s₀ width (fun a => (same a).trans (succ a).symm)
  subst s₀
  obtain ⟨e,keep,row,points⟩ := read pred typed
  refine ⟨b,D,nil,s₁,s₂,s₃,reach,terms,fields,e,keep,row,?_⟩
  let a := slots.map (@HornBinderSyntax.old 11 6)
  have ew : e a.w = w := keep 0
  have ezero : e a.z = z := keep 1
  have ec : e a.count = count := keep 3
  have ep : e a.predicate = pred := keep 4
  have e₀ : e (a.scopes 0) = width := keep 7
  have e₁ : e (a.scopes 1) = s₁ := keep 8
  have program := CheckerSeparationCompiler.ground_program hM e a _ (ew.symm ▸ ow) (ezero.symm ▸ ez)
    (by simpa only [e₀,ec] using succ) (by simpa only [e₁,e₀] using next) row
    (by simpa only [ew,e₀,ep] using layout)
  apply fun opened => And.intro opened (qualify_pair_tests hM params parentZF pres ⟨parent,hp⟩ ⟨product,prodL⟩ parentHS
    zfL core poset productCover ow sourceNat compactHistory space originalFn (checked_pair_tests hM opened (fun _ h => h.1.2.1) (fun _ h => h.2.2)))
  apply open_filter hM d quot qf points checked ⟨count,D,nil,width,rfl,succ,next⟩
  · have canonical := CheckerGuardAssignment.canonical_suffix hM d quot nw fn (fun j => inK _ (inside j)) suffix fields
    have suffixNames := canonical.toSuffix hM
    intro p reached childK condK childE condE pairE guardQ bodyQ
    let vals := CheckerGuardTruth.inputs g.params parent p.child p.condition p.pair
    let reps : Fin 3 → (V).Domain := p.childName ::: p.conditionName ::: p.pairName ::: Fin.elim0
    have names (i : Fin 3) : (V).PairMember I (reps i) (vals (Fin.natAdd 42 i)) E := by
      refine Fin.cases childE (fun j => Fin.cases condE (fun k => Fin.cases pairE (fun t => t.elim0) k) j) i
    have background : (fun i : Fin 42 => vals (i.castAdd 3)) = compilerArguments (M := M) g parent := by
      funext i
      change vals (i.castSucc.castSucc.castSucc) = _
      simp only [vals,CheckerGuardTruth.inputs,appendValue,Fin.lastCases_castSucc,compilerArguments]
    have actual := CheckerGuardAssignment.query hM d reached sourceNat s1 s2 s3 n3 n42 vals reps names
      (background.symm ▸ suffixNames) (CheckerRelocatedQuery.original hM ow guardMove guardQ)
    obtain ⟨U,S,mix,bc,fc,bg⟩ := CheckerGuardAssignment.body_query hM d sourceNat s1 s2 s3 n42 n41 nOne
      condE (compilerArguments (M := M) g parent) suffixNames (CheckerRelocatedQuery.original hM ow bodyMove bodyQ)
    have reading : LeafReading hM w z E H T K B g parent sourceWidth sourceMatrix (nodes 4) (nodes 5) (nodes 6) b D p :=
      ⟨actual,fun child q right => (guardLaw child q p.pair right p.child p.condition childK condK).2 p.stage p.guardCode actual,
        lenArg,jArg,forced,n42,n41,bodyOrigin,U,S,mix,bc,fc,bg,(fun value head => by
          obtain ⟨_,same⟩ := CheckerForcingConnectives.nullary hM _ _ value ow sourceTy head bodyOrigin mix
          exact CheckerForcingConnectives.constant_truth hM d qf reached value (HenkinMixedHeads.typed mix) (same.symm ▸ head)),
        conjunction_at hM d reached (HenkinRebase.natural_fields hM sourceTy).2 bodyOrigin mix⟩
    refine ⟨reading,point_rows hM d quot qf parentZF pres params space (fun u hu => (poset.1 u).mp hu) history sourceTy
      sourceNat s1 s2 s3 originalFn supplied p childE condE pairE reading,?_⟩
    intro childL inP
    have childNatural := ((d.names p.childName).mp ((d.equality p.childName p.child).mp childE).1).1
    obtain ⟨compactD,state,query,col,update,total,fieldsAt⟩ := CheckerCompactSchema.assigned_at_point hM ow ez sourceNat
      nextLo compactInstance mix bc supplied originalFn childNatural childL childE
    have suffixAt : (fun i : Fin 41 => compilerArguments (M := M) g parent i.castSucc) =
        appendValue (g.params 33) g.params := by
      funext i
      simp only [compilerArguments,appendValue,Fin.lastCases_castSucc]
    rw [suffixAt] at bg
    have aligned := CheckerGuardAssignment.alignment hM ow sourceNat s1 s2 s3 n42 n41 nk canonical
      (show compilerArguments (M := M) g parent 33 = compilerArguments (M := M) g parent 40 from rfl) fc
    obtain ⟨hpL,hpc⟩ := (poset.1 p.condition).mp inP
    let fixed (i : Fin 40) : {x // (V).mem x K} := ⟨g.params i,inK _ (params i)⟩
    let column := appendValue (⟨p.condition,condK⟩ : {x // (V).mem x K}) (appendValue (fixed 33) fixed)
    have values : (fun i => (column i).val) = appendValue p.condition (appendValue (g.params 33) g.params) := by
      simp only [column,appendValue,mapLast,fixed]
    have member := CheckerGuardColumns.condition_at_column hM d quot qf reached column
      (((pres.2 _ _).mp hpc).2.2) n42 (values.symm ▸ bg) query
    obtain ⟨other,mixedOther,pointComparison⟩ := CheckerCompactSchema.compare_at_query hM ow compared query
    let arg := w ::: lo ::: z ::: matrix ::: Fin.elim0
    have input : Source.Derives (SourceInterpretation.valuation (V).mem arg) (FormulaCodeSyntax.formulaCode 0 3 1 2) :=
      .hyp ((HenkinRebase.typed_at arg 0 1 2 3).mpr compactInstance.2.1)
    have loNat : (V).mem lo w := SourceInterpretation.read arg (.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ input)))
    refine ⟨compactD,S,state,query,col,bg,update,total,fieldsAt,⟨aligned,member,other,mixedOther,?_⟩,?_,?_⟩
    · intro valid
      exact diagram_agreement hM d reached loNat aligned member (fun i hi q checked =>
        CheckerForcingAgreement.admitted_query hM d quot qf reached parentZF pres params ⟨p.condition,hpL⟩ zfL core
          loNat hi n41 nk col bg total fieldsAt valid checked) (HenkinMixedHeads.typed query) (HenkinMixedHeads.typed mixedOther) pointComparison
    · intro eq left right head
      exact CheckerForcingAgreement.atom hM d quot qf reached parentZF pres params compactHistory compactInstance.2.1 eq head
        ⟨p.condition,hpL⟩ inP hpc n42 compactInstance.2.2.1 query col bg ((space state).mpr total) total fieldsAt
    · intro tail hs sym
      have good : ∀ i x, (V).PairMember I i x state → isHS hM g x := by
        intro i x value
        rcases (update.2 i x).mp value with ⟨_,rfl⟩ | ⟨_,edge⟩
        · exact sym
        · exact hs i x edge
      have actual := (comparison lenArg jArg n42 n41).all_matrices hM lo matrix compactInstance.2.1 compactY compactHistory
        state ((space state).mpr total) (eventually_update I (ModelTransfer.project_models_iff.mp hM) hw sourceNat tail update) good
      exact actual p.condition p.stage compact compactD S p.bodyCode inP reached compactInstance.2.2.1 query
        (fieldsAt.to_column hM ow loNat col) bg
  · change CheckerSeparationCompiler.Program (M := M) w z s₁ (e (HornBinderSyntax.slot 6 2)) (nodes 3) (nodes 7) (nodes 8)
    simpa only [ew,ezero,e₁] using program

/-- The original internal Collection checker bounds witnesses for every
internally typed predicate and every named domain of this particular ground. -/
def CollectionBounds (w z E H T K B L : (V).Domain) :=
  ∀ {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m) (term : Fin m) (domain : (V).Domain),
    v a.w = w → v a.z = z → (V).mem domain K → NameTerm (M := M) w domain (v a.b) (v term) →
    Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a.count a.scopes) →
    HenkinRebase.Typed (M := M) w (v (a.scopes 1)) z (v a.predicate) →
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.count a.z a.b a.D) →
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList a.w a.z a.z a.b a.nil) →
    Source.Formula.Realize (V).mem v (SyntaxTermSyntax.term a.w a.z a.b term) →
    ∃ e : Fin (m+12) → (V).Domain, (∀ i, e (HornBinderSyntax.old 12 i) = v i) ∧
      Source.Formula.Realize (V).mem e (CheckerGroundInstance.collectionFields (a.map (HornBinderSyntax.old 12))
        (HornBinderSyntax.old 12 term) (HornBinderSyntax.slot 12)) ∧
      (WitnessesOn hM w z E H T K B (v (a.scopes 1)) (v a.predicate) (v a.b) (v a.D) (v a.nil) domain →
        (V).PairMember I (v a.b) (e (HornBinderSyntax.slot 12 10)) T) ∧
      ((V).PairMember I (v a.b) (e (HornBinderSyntax.slot 12 10)) T →
        CollectionAt hM w z E H T K B L (v a.b) domain (e (HornBinderSyntax.slot 12 2)) (v (a.scopes 1)) (v a.predicate) (v a.D) (v a.nil)
          [.mixed (e (HornBinderSyntax.slot 12 4)) (v a.nil) (e (HornBinderSyntax.slot 12 3)) z z (v a.b)])

attribute [local irreducible] CheckerGroundInstance.collectionFields CollectionAt WitnessesOn HenkinRebase.Typed HenkinAtoms.NameTerm in
set_option maxHeartbeats 8000000 in
private theorem ground_bounds {w z F H P T X E R K B L J ne base seed}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (d : Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (initial : (V).PairMember I z base H) (label : HenkinTrajectory.Label (M := M) base z z seed) :
    CollectionBounds hM w z E H T K B L := by
  intro m v a term domain hw hz dk name chain typed table nil dom
  have ow := hw.symm ▸ d.omega
  have zero := hz.symm ▸ d.zero
  obtain ⟨e,keep,row⟩ := CheckerGroundInstance.read_collection hM v a term ow zero chain
    (hw.symm ▸ hz.symm ▸ typed) table nil dom
  let r := @HornBinderSyntax.old m 12
  let x := @HornBinderSyntax.slot m 12
  have ew : e (r a.w) = w := (keep a.w).trans hw
  have ez : e (r a.z) = z := (keep a.z).trans hz
  have dw : (V).mem (v a.D) (v a.w) := table.2.2.1.1
  have tw := SourceInterpretation.read v (SyntaxTerms.range (SourceInterpretation.zf hM v) a.w a.z a.b term
    (.hyp ((ConstructibleParameters.omega_at _ v a.w).mpr ow)) (.hyp dom))
  have nt : NameTerm (M := M) (e (r a.w)) domain (e (r a.b)) (e (r term)) := by simpa only [r,keep,hw] using name
  have tr : (V).mem (e (r term)) (e (r a.w)) := by simpa only [r,keep] using! tw
  have dr : (V).mem (e (r a.D)) (e (r a.w)) := by simpa only [r,keep] using dw
  have countNat : (V).mem (v a.count) (v a.w) := table.1
  have cn : (V).mem (e (r a.count)) (e (r a.w)) := by rw [keep,keep]; exact countNat
  have scope := CheckerAtomReading.move (e := e) r (fun i => keep i) chain
  rw [SchemaIndexSyntax.chain_rename] at scope
  have de : Data hM (e (r a.w)) (e (r a.z)) F H P T X E R := ew.symm ▸ ez.symm ▸ d
  have qfe : HenkinTrajectory.QuotedFalse (M := M) (e (r a.w)) F := ew.symm ▸ qf
  refine ⟨e,keep,row,?_,?_⟩
  · intro witnesses
    have bw : (V).mem (v a.b) w := hw ▸ table.2.1.2
    have reached := HenkinGroundTruth.all_scopes hM d qf initial label (v a.b) bw
    have total := collection_totality hM e (a.map r) (r term) x de quot qfe ((keep a.b).symm ▸ reached)
      dk nt tr dr cn scope row (by simpa only [CheckerGroundInstance.Input.map,Function.comp_apply,r,keep,hw,hz] using witnesses)
    simpa only [CheckerGroundInstance.Input.map,Function.comp_apply,r,x,keep] using total
  · intro total
    have tc : (V).PairMember I (e (r a.b)) (e (x 10)) T := by simpa only [r,x,keep] using total
    have bound := collection_at_domain hM e (a.map r) (r term) x parentZF pres de quot qfe
      (ez.symm ▸ initial) (ez.symm ▸ label) dk nt tr dr cn scope row tc
    simpa only [CheckerGroundInstance.Input.map,Function.comp_apply,r,x,keep,hw,hz] using bound

/-- A single represented relation, with the same ordered parameters at any
scope containing them. The witness guard is evaluated in the parent. -/
def NamedRelation (w z E H T K n width pred f : (V).Domain) (test : (V).Domain → (V).Domain → Prop) :=
  ∀ b params nil, Reached hM H b → HenkinNameList.Terms (M := M) w z b n params →
    HenkinNameList.Terms (M := M) w z b z nil →
    (∀ i, (V).mem i n → ∀ t, HenkinNameList.Field (M := M) w params i t ↔
      ∃ value, (V).PairMember I i value f ∧ NameTerm (M := M) w value b t) →
    WitnessReading hM w z E H T K width pred b params nil test

/-- Existential projection into the constructible ground for any internally
typed matrix read with its parameters and with bounded graphs in that ground. -/
def PredicateProjections (w z E H T K B L J : (V).Domain) :=
  ∀ {n one two pred f}, (V).mem n w → (V).SuccessorOf one n → (V).SuccessorOf two one →
    HenkinRebase.Typed (M := M) w two z pred → (V).IsSetFunctionFromTo I f w K →
    ∀ (A : {a // (V).mem a L}) (test : (V).Domain → (V).Domain → Prop),
      NamedRelation hM w z E H T K n two pred f (fun x y => (V).mem y L ∧ test x y) →
      (let N := CodedConstructibleGround.onCode hM L J ⟨A.val,A.property⟩
       ∀ U : N.Carrier .set, ∃ F : N.Carrier .set, ∀ x y : N.Carrier .set,
         (Project.FirstOrderSemantics.reduct N).mem x A → (Project.FirstOrderSemantics.reduct N).mem y U →
         (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember N x y F ↔ test x.val y.val)) →
      ∃ D, (V).mem D L ∧ (∀ x, (V).mem x K → ((V).PairMember I x D B ↔
        (V).PairMember I x A.val B ∧ ∃ y, (V).mem y L ∧ test x y)) ∧
        ∃ U, (V).mem U L ∧ ∀ x, (V).mem x K → (V).PairMember I x D B →
          ∃ y, (V).mem y L ∧ (V).PairMember I y U B ∧ test x y

attribute [local irreducible] HenkinRebase.Typed HenkinAtoms.NameTerm CheckerGroundInstance.fields
  CheckerGroundInstance.collectionFields in
set_option maxHeartbeats 6000000 in
private theorem project_predicates {w z F H P T X E R K B L J base seed ne}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (d : Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (initial : (V).PairMember I z base H) (label : HenkinTrajectory.Label (M := M) base z z seed)
    (bounds : CollectionBounds hM w z E H T K B L) : PredicateProjections hM w z E H T K B L J := by
  intro n one two pred f nw s₁ s₂ typed fn A test names bounded
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have ow := succ_in_omega hM d.omega nw s₁
  have tw := succ_in_omega hM d.omega ow s₂
  obtain ⟨three,s₃,threeNat⟩ := hw.1.2 two tw
  obtain ⟨four,s₄,_⟩ := hw.1.2 three threeNat
  obtain ⟨ex,head,tex⟩ := HenkinUniversalTruth.exists_code hM d.omega ow s₂ typed
  obtain ⟨b,params,nil,rb,table,empty,fields⟩ := HenkinNameList.at_scope hM d quot qf initial label fn nw
  let v : Fin 11 → (V).Domain := w ::: z ::: b ::: n ::: ex ::: params ::: nil ::: one ::: two ::: three ::: four ::: Fin.elim0
  have chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain slots.count slots.scopes) :=
    ⟨(HenkinRebase.succ_at hM v 7 3).mpr s₁,(HenkinRebase.succ_at hM v 8 7).mpr s₂,
      (HenkinRebase.succ_at hM v 9 8).mpr s₃,(HenkinRebase.succ_at hM v 10 9).mpr s₄⟩
  obtain ⟨e,keep,row⟩ := CheckerGroundInstance.read hM v slots d.omega d.zero chain tex
    ((HenkinNameList.terms_at v 0 1 2 3 5).mpr table) ((HenkinNameList.terms_at v 0 1 2 1 6).mpr empty)
  let r := @HornBinderSyntax.old 11 6
  have ew : e (r slots.w) = w := keep 0
  have ez : e (r slots.z) = z := keep 1
  have en : e (r slots.count) = n := keep 3
  have ef : e (r slots.predicate) = ex := keep 4
  have es : e (r (slots.scopes 1)) = two := keep 8
  have eb : e (r slots.b) = b := keep 2
  have et : e (r slots.D) = params := keep 5
  have el : e (r slots.nil) = nil := keep 6
  have steps := CheckerAtomReading.move (e := e) r (fun i => keep i) chain
  rw [SchemaIndexSyntax.chain_rename] at steps
  let active := fun x y => (V).mem y L ∧ test x y
  have reader : WitnessReading hM (e (r slots.w)) (e (r slots.z)) E H T K (e (r (slots.scopes 1))) pred
      (e (r slots.b)) (e (r slots.D)) (e (r slots.nil)) active := by
    rw [ew,ez,es,eb,et,el]
    exact names b params nil rb table empty fields
  obtain ⟨D,dk,positiveK⟩ := positive_at hM e (slots.map r) (HornBinderSyntax.slot 6)
    (ew.symm ▸ ez.symm ▸ d) quot (ew.symm ▸ qf) (ez.symm ▸ initial) (ez.symm ▸ label)
    (ew.symm ▸ en.symm ▸ nw) ((pres.1 _).mp A.property).1 steps row (ew.symm ▸ ef.symm ▸ head) active reader
  have positive (x) (xk : (V).mem x K) : (V).PairMember I x D B ↔
      (V).PairMember I x A.val B ∧ ∃ y, (V).mem y L ∧ test x y := by
    apply (positiveK x xk).trans
    exact and_congr_right fun _ => ⟨fun ⟨y,_,ok⟩ => ⟨y,ok⟩,fun ⟨y,yl,ok⟩ => ⟨y,((pres.1 y).mp yl).1,yl,ok⟩⟩
  obtain ⟨b',s,nil',term,reached,name,tterm,ts,nils,fs⟩ := HenkinNameList.with_domain hM d quot qf initial label fn nw dk
  let v' : Fin 12 → (V).Domain := w ::: z ::: b' ::: n ::: pred ::: s ::: nil' ::: one ::: two ::: three ::: four ::: term ::: Fin.elim0
  let a : CheckerGroundInstance.Input 12 := ⟨0,1,2,3,4,5,6,7 ::: 8 ::: 9 ::: 10 ::: Fin.elim0⟩
  have chain' : Source.Formula.Realize (V).mem v' (SchemaIndexSyntax.chain a.count a.scopes) :=
    ⟨(HenkinRebase.succ_at hM v' 7 3).mpr s₁,(HenkinRebase.succ_at hM v' 8 7).mpr s₂,
      (HenkinRebase.succ_at hM v' 9 8).mpr s₃,(HenkinRebase.succ_at hM v' 10 9).mpr s₄⟩
  obtain ⟨_,_,_,total,collect⟩ := bounds v' a 11 D rfl rfl dk name chain' typed
    ((HenkinNameList.terms_at v' 0 1 2 3 5).mpr ts) ((HenkinNameList.terms_at v' 0 1 2 1 6).mpr nils)
    ((HenkinAtoms.term_at v' 0 1 2 11).mpr tterm)
  have read : WitnessReading hM w z E H T K two pred b' s nil' active := names b' s nil' reached ts nils fs
  have witnesses : WitnessesOn hM w z E H T K B two pred b' s nil' D := by
    intro x xk inside
    obtain ⟨_,y,yl,ok⟩ := (positive x xk).mp inside
    have yk := ((pres.1 y).mp yl).1
    exact ⟨y,yk,fun _ _ _ _ xa ya stage query => (read xk yk xa ya stage query).mpr ⟨yl,ok⟩⟩
  have collection := collect (total witnesses)
  refine ⟨D,CollectionAt.project hM parentZF pres dk A test positive collection
    (fun xk yk xa ya stage hit query => (read xk yk xa ya stage query).mp hit) bounded,positive,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,U,_,ul,atSubject⟩ := collection
  refine ⟨U.val,ul,?_⟩
  intro x xk xd
  obtain ⟨_,_,_,y,_,_,_,_,nameX,yk,_,cut,nameY,stage,hit,_,original⟩ := atSubject x xk xd
  obtain ⟨yl,tested⟩ := (read xk yk nameX.1 nameY.1 stage original).mp hit
  exact ⟨y,yl,cut yl,tested⟩

private abbrev headName (z name i c : (V).Domain) := i = z ∧ c = name

/-- A formula on a single ground object, including a set-coded assignment. -/
def UnaryReading (w z E H T K one raw : (V).Domain) (accepts : (V).Domain → Prop) :=
  ∀ {x ar stage q}, (V).mem x K → (V).PairMember I ar x E → Reached hM H stage →
    CheckerNamedOpening.Direct (M := M) w z one z stage raw q (headName (M := M) z ar) (fun _ _ => False) →
    ((V).PairMember I stage q T ↔ accepts x)

private abbrev TwoQuery (w z two raw b out yr ar : (V).Domain) :=
  CheckerNamedOpening.Direct (M := M) w z two z b raw out
    (CheckerNamedOpening.push (M := M) z yr (headName (M := M) z ar)) (fun _ _ => False)

include hM in
private theorem num_step {i j} (k : Nat) (num : HenkinAssignment.Num (M := M) k i) (su : (V).SuccessorOf j i) :
    HenkinAssignment.Num (M := M) (k+1) j := by
  let v := j ::: i ::: Fin.elim0
  exact (HenkinAssignment.num_at v (k+1) 0).mp (SourceInterpretation.read v (SyntaxNumeralSyntax.intro_succ k 0 1
    (.hyp ((HenkinAssignment.num_at v k 1).mpr num)) (.hyp ((HenkinRebase.succ_at hM v 0 1).mpr su))))

private theorem binary_guard {w z F H P T X E R K B ne one two}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (s₁ : (V).SuccessorOf one z) (s₂ : (V).SuccessorOf two one)
    (body : Source.Formula 2) :
    ∃ raw, HenkinRebase.Typed (M := M) w two z raw ∧ ∀ {y x yr ar stage q}
      (yk : (V).mem y K) (xk : (V).mem x K), (V).PairMember I yr y E → (V).PairMember I ar x E → Reached hM H stage →
      TwoQuery (M := M) w z two raw stage q yr ar → ((V).PairMember I stage q T ↔
        Source.Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem
          ((⟨y,yk⟩ : {s // (V).mem s K}) ::: ⟨x,xk⟩ ::: Fin.elim0) body) := by
  let phi : PureSyntaxQuotation.Fm (Project.fo_bound_context 2) (Project.fo_bound_context 0) :=
    Syntax.formula (fun i => .bvar (Project.fo_bound_variable i)) body
  have n₀ : HenkinAssignment.Num (M := M) 0 z := d.zero
  have n₁ := num_step hM 0 n₀ s₁
  have n₂ := num_step hM 1 n₁ s₂
  obtain ⟨raw,quote,typed⟩ := HenkinInstantiation.quotation hM phi d.omega
    (by simpa only [Project.fo_bound_context,List.length_replicate] using n₂)
    (by simpa only [Project.fo_bound_context,List.length_replicate] using n₀)
  refine ⟨raw,typed,?_⟩
  intro y x yr ar stage q yk xk ey ex rb direct
  obtain ⟨D,S,mix,col,_⟩ := direct
  let vals : Fin 2 → {s // (V).mem s K} := ⟨y,yk⟩ ::: ⟨x,xk⟩ ::: Fin.elim0
  let ns : Fin 2 → (V).Domain := yr ::: ar ::: Fin.elim0
  let idx : Fin 2 → (V).Domain := z ::: one ::: Fin.elim0
  have named (i : Fin 2) : (V).PairMember I (ns i) (vals i).val E :=
    Fin.cases ey (fun j => Fin.cases ex (fun t => t.elim0) j) i
  have nums (i : Fin 2) : HenkinAssignment.Num (M := M) i.val (idx i) :=
    Fin.cases n₀ (fun j => Fin.cases n₁ (fun t => t.elim0) j) i
  have inside (i : Fin 2) : (V).mem (idx i) two :=
    Fin.cases ((s₂ z).mpr (Or.inl s₁.predecessor_mem)) (fun j => Fin.cases s₂.predecessor_mem (fun t => t.elim0) j) i
  have field (i : Fin 2) : CheckerNamedOpening.push (M := M) z yr (headName (M := M) z ar) (idx i) (ns i) :=
    Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun j => Fin.cases (Or.inr ⟨z,s₁,rfl,rfl⟩) (fun t => t.elim0) j) i
  have layout : ForcingAtomicMonoImages.routedQuote (Fin.natAdd 0) (Fin.castAdd 2) phi =
      Syntax.formula (fun i => .fvar (Project.fo_bound_variable i)) body := by
    dsimp only [phi]
    rw [ForcingAtomicMonoImages.routed_formula]
    congr 1
    funext i
    simp only [YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,ForcingRelationSource.mapping_at]
    exact congrArg (fun j : Fin 2 => (.fvar (Project.fo_bound_variable j) : PureSyntaxQuotation.Tm [] (Project.fo_bound_context 2)))
      (show Fin.natAdd 0 i = i from Fin.ext (Nat.zero_add i.val))
  apply CheckerGuardTruth.source_tables hM (ne := ne) d quot qf rb phi body layout vals n₂ n₀ _ (fun j => j.elim0) quote mix
  intro i
  have nw := ((d.names (ns i)).mp ((d.equality _ _).mp (named i)).1).1
  obtain ⟨t,atI,nt⟩ := col (idx i) (inside i) (ns i) nw (field i)
  have atIndex : Fin.natAdd 0 i = i := Fin.ext (Nat.zero_add i.val)
  refine ⟨ns i,t,nw,nt,?_,?_⟩
  · exact Eq.mp (congrArg (fun j : Fin 2 => (V).PairMember I (ns i) (vals j).val E) atIndex.symm) (named i)
  intro j nj
  let v := j ::: idx i ::: Fin.elim0
  have eq : j = idx i := SourceInterpretation.read v (SyntaxNumerals.unique (SourceInterpretation.zf hM v) i.val 0 1
    (.hyp ((HenkinAssignment.num_at v _ 0).mpr nj)) (.hyp ((HenkinAssignment.num_at v _ 1).mpr (nums i))))
  exact eq.symm ▸ atI

/-- Form an actual code for the projection of a unary predicate along a
fixed binary formula. The subject of the child remains the new witness. -/
private theorem projection_codes {w z F H P T X E R K B ne one two χ}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (s₁ : (V).SuccessorOf one z) (s₂ : (V).SuccessorOf two one)
    (body : Source.Formula 2) (link : (V).Domain → (V).Domain → Prop) (child : (V).Domain → Prop)
    (law : ∀ (x y : {s // (V).mem s K}), Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem (y ::: x ::: Fin.elim0) body ↔ link x.val y.val)
    (tc : HenkinRebase.Typed (M := M) w one z χ) (childRead : UnaryReading hM w z E H T K one χ child) :
    ∃ matrix next, HenkinRebase.Typed (M := M) w two z matrix ∧ HenkinRebase.Typed (M := M) w one z next ∧
      (∀ {x y yr ar stage q}, (V).mem x K → (V).mem y K → (V).PairMember I ar x E → (V).PairMember I yr y E →
        Reached hM H stage → TwoQuery (M := M) w z two matrix stage q yr ar → ((V).PairMember I stage q T ↔ link x y ∧ child y)) ∧
      UnaryReading hM w z E H T K one next (fun x => ∃ y, (V).mem y K ∧ link x y ∧ child y) := by
  have ow := succ_in_omega hM d.omega d.zero_mem s₁
  have tw := succ_in_omega hM d.omega ow s₂
  obtain ⟨guard,tg,atGuard⟩ := binary_guard hM (ne := ne) d quot qf s₁ s₂ body
  obtain ⟨wide,wideTy,atWide⟩ := CheckerCollectionProjection.append_slot hM d.omega ow tw s₂ tc
  obtain ⟨matrix,join,tm⟩ := checked_conjunction hM d.omega tg wideTy
  obtain ⟨next,head,tn⟩ := HenkinUniversalTruth.exists_code hM d.omega ow s₂ tm
  have points {x y yr ar stage q} (xk : (V).mem x K) (yk : (V).mem y K) (xa : (V).PairMember I ar x E)
      (ya : (V).PairMember I yr y E) (rs : Reached hM H stage) (query : TwoQuery (M := M) w z two matrix stage q yr ar) :
      (V).PairMember I stage q T ↔ link x y ∧ child y := by
    obtain ⟨D,S,mix,bd,fr⟩ := query
    obtain ⟨l,r,both,left,right⟩ := HenkinMixedHeads.binary_kind hM 0 d.omega join mix
    have first := (atGuard yk xk ya xa rs ⟨D,S,left,bd,fr⟩).trans (law ⟨x,xk⟩ ⟨y,yk⟩)
    have narrow : CheckerNamedOpening.Direct (M := M) w z one z stage χ r (headName (M := M) z yr) (fun _ _ => False) :=
      atWide (wide := CheckerNamedOpening.push (M := M) z yr (headName (M := M) z ar)) (fun _ _ _ h => Or.inl h) ⟨D,S,right,bd,fr⟩
    exact (conjunction_truth hM d rs (HenkinMixedHeads.typed left) (HenkinMixedHeads.typed right) (HenkinMixedHeads.typed mix) both).trans
      (and_congr first (childRead yk ya rs narrow))
  refine ⟨matrix,next,tm,tn,@points,?_⟩
  intro x ar stage q xk xa rs query
  obtain ⟨D,S,mix,bd,fr⟩ := query
  let ops : List (Operation (V).Domain) := [.mixed D S one z z stage]
  have root : CheckerPointOpening.run hM w ops next q := ⟨_,mix,rfl⟩
  apply physical_binder_value hM false d quot qf rs head ops root (HenkinMixedHeads.typed mix) (fun y => link x y ∧ child y)
  intro y yr later out after yk rb inst atY _
  exact points xk yk xa atY.1 rb (CheckerNamedOpening.binder hM false d.omega d.zero s₂ head ⟨D,S,mix,bd,fr⟩ inst)

/-- Pull a fixed binary relation of the Jensen ground back to the two
actual Henkin names. Both coordinates must belong to that ground. -/
private theorem ground_link {K B L J} (seed : {s // (V).mem s L}) {ne}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (rel : Project.BinarySchema 0) :
    let N := CodedConstructibleGround.onCode hM L J ⟨seed.val,seed.property⟩
    let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
    ∃ body : Source.Formula 2, ∀ x y : {s // (V).mem s K}, Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem (y ::: x ::: Fin.elim0) body ↔
      ∃ (xl : (V).mem x.val L) (yl : (V).mem y.val L), rel.denote env ⟨x.val,xl⟩ ⟨y.val,yl⟩ := by
  let N := CodedConstructibleGround.onCode hM L J ⟨seed.val,seed.property⟩
  let K₀ := CodedConstructibleGround.onCode hM K B ne
  let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
  have zfL : FirstOrder.Theory.Models N nativeZF := fun p hp =>
    (CodedConstructibleGround.same_L hM parentZF pres p).mp (ConstructibleSource.model_zf parentZF p hp)
  let raw : Source.Formula 2 := ProjectDecode.formula id rel.body rel.freeClosed
  let dom := ConstructibleSource.domain
  refine ⟨(Relativization.domain dom 0).conj ((Relativization.domain dom 1).conj (Relativization.formula dom raw)),?_⟩
  intro x y
  let v := y ::: x ::: Fin.elim0
  have inside (i : Fin 2) : Source.Formula.Realize (Project.FirstOrderSemantics.reduct K₀).mem v
      (Relativization.domain dom i) ↔ (V).mem (v i).val L := by
    refine (ConstructibleSource.domain_at parentZF v i).trans ((CodedConstructibleGround.domain_agrees hM parentZF (v i)).symm.trans ?_)
    exact ⟨fun h => (pres.1 _).mpr ⟨(v i).property,h⟩,fun h => ((pres.1 _).mp h).2⟩
  have law (xl : (V).mem x.val L) (yl : (V).mem y.val L) : Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct K₀).mem v (Relativization.formula dom raw) ↔
      rel.denote env ⟨x.val,xl⟩ ⟨y.val,yl⟩ := by
    let left : N.Carrier .set := ⟨x.val,xl⟩
    let right : N.Carrier .set := ⟨y.val,yl⟩
    let u := right ::: left ::: Fin.elim0
    have agrees : CodedConstructibleGround.inParent hM pres ∘ u = v := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
    have relative := CodedConstructibleGround.relative_at hM (neL := ⟨seed.val,seed.property⟩) parentZF pres u raw
    have shifted := congrArg (fun a : Fin 2 → K₀.Carrier .set =>
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct K₀).mem a (Relativization.formula dom raw)) agrees.symm
    apply ((Iff.of_eq shifted).trans relative).trans
    have decoded := ForcingCodeSelection.decode_realizes zfL (id : Fin 2 → Fin 2) rel.body rel.freeClosed u (fun _ => seed)
    apply decoded.trans
    change Project.Formula.satisfies _ rel.body ↔ Project.Formula.satisfies ((env.push left).push right) rel.body
    have same : (⟨u,fun _ => seed⟩ : Env (Project.FirstOrderSemantics.reduct N) 2) = (env.push left).push right := by
      have cols : u = ((env.push left).push right).bound := by
        funext i
        exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
      exact congrArg (fun f : Fin 2 → N.Carrier .set => (⟨f,fun _ => seed⟩ : Env (Project.FirstOrderSemantics.reduct N) 2)) cols
    exact Iff.of_eq (congrArg (fun e => Project.Formula.satisfies e rel.body) same)
  constructor
  · rintro ⟨hy,hx,hit⟩
    have yl := (inside 0).mp hy
    have xl := (inside 1).mp hx
    exact ⟨xl,yl,(law xl yl).mp hit⟩
  · rintro ⟨xl,yl,hit⟩
    exact ⟨(inside 0).mpr yl,(inside 1).mpr xl,(law xl yl).mpr hit⟩

/-- A represented unary class with a cut on each ground set is closed under
projection along any fixed ground relation. The new unary checker code also
works as the child of another projection. -/
theorem represented_projection {w z F H P T X E R K B L J ne one two χ}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (d : Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (projections : PredicateProjections hM w z E H T K B L J)
    (s₁ : (V).SuccessorOf one z) (s₂ : (V).SuccessorOf two one) (seed : {s // (V).mem s L}) (rel : Project.BinarySchema 0)
    (tc : HenkinRebase.Typed (M := M) w one z χ) (child : (V).Domain → Prop) (reads : UnaryReading hM w z E H T K one χ child) :
    let N := CodedConstructibleGround.onCode hM L J ⟨seed.val,seed.property⟩
    let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
    let traces := fun (p : (V).Domain → Prop) => ∀ U : N.Carrier .set, ∃ C : N.Carrier .set, ∀ y : N.Carrier .set,
      (Project.FirstOrderSemantics.reduct N).mem y C ↔ (Project.FirstOrderSemantics.reduct N).mem y U ∧ p y.val
    let test := fun (t : (V).Domain) => ∃ (ht : (V).mem t L) (y : N.Carrier .set), rel.denote env ⟨t,ht⟩ y ∧ child y.val
    traces child → ∃ next, HenkinRebase.Typed (M := M) w one z next ∧ UnaryReading hM w z E H T K one next test ∧
      ∀ A : N.Carrier .set, (∃ C : N.Carrier .set, ∀ t : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem t C ↔
        (Project.FirstOrderSemantics.reduct N).mem t A ∧ test t.val) ∧
        ∃ U : N.Carrier .set, ∀ t : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem t A → test t.val →
          ∃ y : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem y U ∧ rel.denote env t y ∧ child y.val := by
  let N := CodedConstructibleGround.onCode hM L J ⟨seed.val,seed.property⟩
  let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
  let link := fun t v => ∃ (ht : (V).mem t L) (hv : (V).mem v L), rel.denote env ⟨t,ht⟩ ⟨v,hv⟩
  let test := fun (t : (V).Domain) => ∃ (ht : (V).mem t L) (y : N.Carrier .set), rel.denote env ⟨t,ht⟩ y ∧ child y.val
  dsimp only
  intro cuts
  have zfL : FirstOrder.Theory.Models N nativeZF := fun p hp =>
    (CodedConstructibleGround.same_L hM parentZF pres p).mp (ConstructibleSource.model_zf parentZF p hp)
  obtain ⟨body,law⟩ := ground_link hM seed parentZF pres rel
  obtain ⟨matrix,next,tm,tn,points,all⟩ := projection_codes hM d quot qf s₁ s₂ body link child law tc reads
  have inK {t} (h : (V).mem t L) := ((pres.1 t).mp h).1
  have iff_test (t) : (∃ y, (V).mem y K ∧ link t y ∧ child y) ↔ test t := by
    constructor
    · rintro ⟨y,_,⟨ht,hy,edge⟩,yes⟩
      exact ⟨ht,⟨y,hy⟩,edge,yes⟩
    · rintro ⟨ht,y,edge,yes⟩
      exact ⟨y.val,inK y.property,⟨ht,y.property,edge⟩,yes⟩
  refine ⟨next,tn,fun hx xa rs query => (all hx xa rs query).trans (iff_test _),?_⟩
  intro A
  obtain ⟨dummy,fn,_⟩ := ZF.exists_constantFunction (ModelTransfer.project_models_iff.mp hM) I (source := w) (inK seed.property)
  let matrixTest := fun x y => link x y ∧ child y
  have named : NamedRelation hM w z E H T K z two matrix dummy (fun x y => (V).mem y L ∧ matrixTest x y) := by
    intro b params nil _ _ _ _ x y ar yr stage q xk yk xa ya rs query
    obtain ⟨D,S,mix,bd,_⟩ := query
    have compact : TwoQuery (M := M) w z two matrix stage q yr ar := by
      refine ⟨D,S,mix,?_,fun _ _ _ _ h => h.elim⟩
      intro i hi c cw name
      apply bd i hi c cw
      rcases name with first | ⟨j,sj,atZero⟩
      · exact Or.inl first
      · exact Or.inr ⟨j,sj,Or.inl atZero⟩
    refine (points xk yk xa ya rs compact).trans ⟨fun ok => ?_,fun h => h.2⟩
    obtain ⟨_,hy,_⟩ := ok.1
    exact ⟨hy,ok⟩
  obtain ⟨D,dl,exactly,U,ul,bounds⟩ := projections d.zero_mem s₁ s₂ tm fn A matrixTest named (by
    dsimp only
    intro U
    obtain ⟨C,cut⟩ := cuts U
    obtain ⟨F,atF⟩ := ConstructibleAssignmentCode.restricted_graph zfL rel env A U C (fun t => child t.val) cut
    refine ⟨F,fun x y xa yu => (atF x y xa yu).trans (and_congr ?_ Iff.rfl)⟩
    exact ⟨fun h => ⟨x.property,y.property,h⟩,fun ⟨_,_,h⟩ => h⟩)
  have edge (t y : N.Carrier .set) : (Project.FirstOrderSemantics.reduct N).mem t y ↔ (V).PairMember I t.val y.val B :=
    ⟨fun h => ((pres.2 _ _).mp h).2.2,fun h => (pres.2 _ _).mpr ⟨t.property,y.property,h⟩⟩
  have atD (t : N.Carrier .set) : (V).PairMember I t.val D B ↔ (Project.FirstOrderSemantics.reduct N).mem t A ∧ test t.val := by
    apply (exactly t.val (inK t.property)).trans (and_congr (edge t A).symm ?_)
    constructor
    · rintro ⟨y,hy,⟨ht,_,relates⟩,yes⟩
      exact ⟨ht,⟨y,hy⟩,relates,yes⟩
    · rintro ⟨ht,y,relates,yes⟩
      exact ⟨y.val,y.property,⟨ht,y.property,relates⟩,yes⟩
  refine ⟨⟨⟨D,dl⟩,fun t => (edge t ⟨D,dl⟩).trans (atD t)⟩,⟨U,ul⟩,?_⟩
  intro t ta yes
  obtain ⟨y,yl,atU,⟨_,_,relates⟩,childY⟩ := bounds t.val (inK t.property) ((atD t).mpr ⟨ta,yes⟩)
  exact ⟨⟨y,yl⟩,(edge ⟨y,yl⟩ ⟨U,ul⟩).mpr atU,relates,childY⟩

/-- One checker code represents the predicate on K. Each of its restrictions to
a set in the constructible ground is represented by a set of that ground. -/
def Traced (w z E H T K L J one : (V).Domain) (ne : ∃ t, (V).mem t L) (pred : (V).Domain → Prop) :=
  let N := CodedConstructibleGround.onCode hM L J ne
  ∃ χ, HenkinRebase.Typed (M := M) w one z χ ∧ UnaryReading hM w z E H T K one χ pred ∧
    ∀ U : N.Carrier .set, ∃ C : N.Carrier .set, ∀ y : N.Carrier .set,
      (Project.FirstOrderSemantics.reduct N).mem y C ↔ (Project.FirstOrderSemantics.reduct N).mem y U ∧ pred y.val

theorem Traced.falsum {w z F H P T X E R K L J ne one}
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L J ne) nativeZF)
    (d : Data hM w z F H P T X E R) (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (oneW : (V).mem one w) :
    Traced hM w z E H T K L J one ne (fun _ => False) := by
  refine ⟨F,HenkinAtomicTruth.falsum_typed hM d.omega oneW d.zero_mem qf,?_,?_⟩
  · intro x name stage q _ _ _ query
    obtain ⟨D,S,mix,_,_⟩ := query
    obtain rfl := HenkinMixedHeads.falsum hM d.omega qf mix
    exact ⟨HenkinTheory.excludes_falsum hM d.omega qf d.carrier d.path d.theory stage,False.elim⟩
  intro U
  obtain ⟨C,cut⟩ := KP.difference_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp zfL)) U U
  exact ⟨C,fun y => (cut y).trans ⟨fun ⟨hu,nu⟩ => (nu hu).elim,fun h => h.2.elim⟩⟩

theorem Traced.complement {w z F H P T X E R K L J ne one} {pred : (V).Domain → Prop}
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L J ne) nativeZF)
    (d : Data hM w z F H P T X E R) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (oneW : (V).mem one w) (h : Traced hM w z E H T K L J one ne pred) :
    Traced hM w z E H T K L J one ne (fun x => ¬ pred x) := by
  obtain ⟨χ,typed,reads,cuts⟩ := h
  have tf := HenkinAtomicTruth.falsum_typed hM d.omega oneW d.zero_mem qf
  obtain ⟨next,hd,tn⟩ := HenkinEquality.arrow hM d.omega typed tf
  refine ⟨next,tn,?_,?_⟩
  · intro x name stage q inside named reached query
    obtain ⟨D,S,mix,bd,fr⟩ := query
    obtain ⟨l,r,both,left,right⟩ := HenkinMixedHeads.binary hM d.omega hd mix
    obtain rfl := HenkinMixedHeads.falsum hM d.omega qf right
    have old := reads inside named reached ⟨D,S,left,bd,fr⟩
    have ir := HenkinImplicationTruth.iff_imp hM d qf reached (HenkinMixedHeads.typed left) (HenkinMixedHeads.typed right)
      (HenkinMixedHeads.typed mix) both
    have no := HenkinTheory.excludes_falsum hM d.omega qf d.carrier d.path d.theory stage
    exact ir.trans ⟨fun imp yes => no (imp (old.mpr yes)),fun neg hit => (neg (old.mp hit)).elim⟩
  intro U
  obtain ⟨C,cut⟩ := cuts U
  obtain ⟨A,sub⟩ := KP.difference_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp zfL)) C U
  exact ⟨A,fun y => (sub y).trans ⟨fun ⟨hu,neg⟩ => ⟨hu,fun yes => neg ((cut y).mpr ⟨hu,yes⟩)⟩,
    fun ⟨hu,no⟩ => ⟨hu,fun hc => no ((cut y).mp hc).2⟩⟩⟩

theorem Traced.inter {w z F H P T X E R K L J ne one} {a b : (V).Domain → Prop}
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L J ne) nativeZF)
    (d : Data hM w z F H P T X E R) (ha : Traced hM w z E H T K L J one ne a) (hb : Traced hM w z E H T K L J one ne b) :
    Traced hM w z E H T K L J one ne (fun x => a x ∧ b x) := by
  obtain ⟨l,tl,hl,lc⟩ := ha
  obtain ⟨r,tr,hr,rc⟩ := hb
  obtain ⟨next,head,tn⟩ := checked_conjunction hM d.omega tl tr
  refine ⟨next,tn,?_,?_⟩
  · intro x name stage q inside named reached query
    obtain ⟨D,S,mix,bd,fr⟩ := query
    obtain ⟨u,v,both,left,right⟩ := HenkinMixedHeads.binary_kind hM 0 d.omega head mix
    exact (conjunction_truth hM d reached (HenkinMixedHeads.typed left) (HenkinMixedHeads.typed right) (HenkinMixedHeads.typed mix) both).trans
      (and_congr (hl inside named reached ⟨D,S,left,bd,fr⟩) (hr inside named reached ⟨D,S,right,bd,fr⟩))
  intro U
  obtain ⟨A,atA⟩ := lc U
  obtain ⟨B,atB⟩ := rc U
  obtain ⟨C,atC⟩ := KP.intersection_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp zfL)) A B
  refine ⟨C,fun y => (atC y).trans ((and_congr (atA y) (atB y)).trans ?_)⟩
  exact ⟨fun ⟨⟨hu,yes⟩,_,yes'⟩ => ⟨hu,yes,yes'⟩,fun ⟨hu,yes,yes'⟩ => ⟨⟨hu,yes⟩,hu,yes'⟩⟩

theorem Traced.project {w z F H P T X E R K B L J ne one two} {child : (V).Domain → Prop}
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L J) (d : Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (projections : PredicateProjections hM w z E H T K B L J) (s₁ : (V).SuccessorOf one z) (s₂ : (V).SuccessorOf two one)
    (seed : {s // (V).mem s L}) (rel : Project.BinarySchema 0) (h : Traced hM w z E H T K L J one ⟨seed.val,seed.property⟩ child) :
    let N := CodedConstructibleGround.onCode hM L J ⟨seed.val,seed.property⟩
    let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
    Traced hM w z E H T K L J one ⟨seed.val,seed.property⟩ (fun t => ∃ (ht : (V).mem t L) (y : N.Carrier .set),
      rel.denote env ⟨t,ht⟩ y ∧ child y.val) := by
  obtain ⟨χ,tc,reads,cuts⟩ := h
  obtain ⟨ψ,ty,see,sets⟩ := represented_projection hM parentZF pres d quot qf projections s₁ s₂ seed rel tc child reads cuts
  exact ⟨ψ,ty,see,fun A => (sets A).1⟩

/-- Reify the reading into the formula used in ambient ZF separation and
induction. The canonical query always exists, including for nonstandard codes. -/
theorem Traced.encoded (s : CheckerUnaryQuery.Frame (V).Domain) {F P X R B base seed ne}
    (d : Data hM s.w s.z F s.stages P s.truths X s.names R)
    (quot : HenkinQuotient.Presentation hM X s.names R s.parent B) (qf : HenkinTrajectory.QuotedFalse (M := M) s.w F)
    (initial : (V).PairMember I s.z base s.stages) (label : HenkinTrajectory.Label (M := M) base s.z s.z seed)
    (one : (V).SuccessorOf s.one s.z) (sub : ∀ t, (V).mem t s.ground → (V).mem t s.parent) {pred : (V).Domain → Prop}
    (h : Traced hM s.w s.z s.names s.stages s.truths s.parent s.ground s.member s.one ne pred) :
    ∃ χ, CheckerUnaryQuery.Coded hM s χ ∧ ∀ x, (V).mem x s.parent → (CheckerUnaryQuery.Accepted hM s χ x ↔ pred x) := by
  obtain ⟨χ,typed,reads,cuts⟩ := h
  have same (x) (hx : (V).mem x s.parent) : CheckerUnaryQuery.Accepted hM s χ x ↔ pred x := by
    have eq := HenkinCongruence.refl hM d ((quot.names x).mp hx).1
    constructor
    · rintro ⟨b,q,query,hit⟩
      exact (reads hx eq query.1 (CheckerUnaryQuery.Query.direct hM query)).mp hit
    · intro yes
      obtain ⟨b,q,query⟩ := CheckerUnaryQuery.exists_query hM s d quot qf initial label (num_step hM 0 d.zero one) typed hx
      exact ⟨b,q,query,(reads hx eq query.1 (CheckerUnaryQuery.Query.direct hM query)).mpr yes⟩
  refine ⟨χ,⟨typed,?_,?_⟩,same⟩
  · intro x hx a _ b q eq query
    exact (reads hx eq query.1 (CheckerUnaryQuery.Query.direct hM query)).trans (same x hx).symm
  intro U hu
  obtain ⟨C,spec⟩ := cuts ⟨U,hu⟩
  exact ⟨C.val,C.property,fun y hy => (spec ⟨y,hy⟩).trans (and_congr Iff.rfl (same y (sub y hy)).symm)⟩

theorem traced_of_code (s : CheckerUnaryQuery.Frame (V).Domain) {F P X R ne χ}
    (d : Data hM s.w s.z F s.stages P s.truths X s.names R) (one : (V).SuccessorOf s.one s.z)
    (h : CheckerUnaryQuery.Coded hM s χ) :
    Traced hM s.w s.z s.names s.stages s.truths s.parent s.ground s.member s.one ne (CheckerUnaryQuery.Accepted hM s χ) := by
  refine ⟨χ,h.1,?_,?_⟩
  · intro x a b q hx eq reached direct
    have aw := ((d.names a).mp ((d.equality a x).mp eq).1).1
    exact h.2.1 x hx a aw b q eq (CheckerUnaryQuery.of_direct hM aw one.predecessor_mem reached direct)
  intro U
  obtain ⟨C,hc,cut⟩ := h.2.2 U.val U.property
  exact ⟨⟨C,hc⟩,fun y => cut y.val y.property⟩

/-- All witnesses are codes in the ambient omega. Projection quantifies over
the same constructible ground on which the original forcing operates. -/
structure TraceAlgebra (s : CheckerUnaryQuery.Frame (V).Domain) (seed : {x // (V).mem x s.ground}) : Prop where
  top : ∃ χ, CheckerUnaryQuery.Coded hM s χ ∧ ∀ x : {x // (V).mem x s.ground}, CheckerUnaryQuery.Accepted hM s χ x.val
  complement : ∀ {χ}, CheckerUnaryQuery.Coded hM s χ → ∃ ψ, CheckerUnaryQuery.Coded hM s ψ ∧
    ∀ x : {x // (V).mem x s.ground}, CheckerUnaryQuery.Accepted hM s ψ x.val ↔ ¬ CheckerUnaryQuery.Accepted hM s χ x.val
  inter : ∀ {χ τ}, CheckerUnaryQuery.Coded hM s χ → CheckerUnaryQuery.Coded hM s τ → ∃ ψ, CheckerUnaryQuery.Coded hM s ψ ∧
    ∀ x : {x // (V).mem x s.ground}, CheckerUnaryQuery.Accepted hM s ψ x.val ↔ CheckerUnaryQuery.Accepted hM s χ x.val ∧ CheckerUnaryQuery.Accepted hM s τ x.val
  project : let N := CodedConstructibleGround.onCode hM s.ground s.member ⟨seed.val,seed.property⟩
    let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
    ∀ (rel : Project.BinarySchema 0) {χ}, CheckerUnaryQuery.Coded hM s χ → ∃ ψ, CheckerUnaryQuery.Coded hM s ψ ∧
      ∀ x : N.Carrier .set, CheckerUnaryQuery.Accepted hM s ψ x.val ↔
        ∃ y : N.Carrier .set, rel.denote env x y ∧ CheckerUnaryQuery.Accepted hM s χ y.val

  collect : let N := CodedConstructibleGround.onCode hM s.ground s.member ⟨seed.val,seed.property⟩
    let env : Env (Project.FirstOrderSemantics.reduct N) 0 := ⟨Fin.elim0,fun _ => seed⟩
    ∀ (rel : Project.BinarySchema 0) {χ}, CheckerUnaryQuery.Coded hM s χ → ∀ A : N.Carrier .set,
      ∃ U : N.Carrier .set, ∀ x : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem x A →
        (∃ y : N.Carrier .set, rel.denote env x y ∧ CheckerUnaryQuery.Accepted hM s χ y.val) →
          ∃ y : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem y U ∧ rel.denote env x y ∧ CheckerUnaryQuery.Accepted hM s χ y.val

private theorem trace_algebra (s : CheckerUnaryQuery.Frame (V).Domain) {F P X R B base seed two ne}
    (d : Data hM s.w s.z F s.stages P s.truths X s.names R) (quot : HenkinQuotient.Presentation hM X s.names R s.parent B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) s.w F) (initial : (V).PairMember I s.z base s.stages)
    (label : HenkinTrajectory.Label (M := M) base s.z s.z seed) (one : (V).SuccessorOf s.one s.z) (twoS : (V).SuccessorOf two s.one)
    (parentZF : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM s.parent B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM s.parent B s.ground s.member)
    (proj : PredicateProjections hM s.w s.z s.names s.stages s.truths s.parent B s.ground s.member)
    (u : {x // (V).mem x s.ground}) : TraceAlgebra hM s u := by
  let N := CodedConstructibleGround.onCode hM s.ground s.member ⟨u.val,u.property⟩
  have zfL : FirstOrder.Theory.Models N nativeZF := fun p hp =>
    (CodedConstructibleGround.same_L hM parentZF pres p).mp (ConstructibleSource.model_zf parentZF p hp)
  have oneW := succ_in_omega hM d.omega d.zero_mem one
  have sub (x) (hx : (V).mem x s.ground) := ((pres.1 x).mp hx).1
  have encode {pred} := @Traced.encoded M hM s F P X R B base seed ⟨u.val,u.property⟩ d quot qf initial label one sub pred
  have decode {χ} := @traced_of_code M hM s F P X R ⟨u.val,u.property⟩ χ d one
  constructor
  · obtain ⟨χ,ok,truth⟩ := encode (Traced.complement hM zfL d qf oneW (Traced.falsum hM zfL d qf oneW))
    exact ⟨χ,ok,fun x => (truth x.val (sub _ x.property)).mpr id⟩
  · intro χ hc
    obtain ⟨ψ,ok,truth⟩ := encode (Traced.complement hM zfL d qf oneW (decode hc))
    exact ⟨ψ,ok,fun x => truth x.val (sub _ x.property)⟩
  · intro χ τ hc ht
    obtain ⟨ψ,ok,truth⟩ := encode (Traced.inter hM zfL d (decode hc) (decode ht))
    exact ⟨ψ,ok,fun x => truth x.val (sub _ x.property)⟩
  · dsimp only
    intro rel χ hc
    obtain ⟨ψ,ok,truth⟩ := encode (Traced.project hM parentZF pres d quot qf proj one twoS u rel (decode hc))
    exact ⟨ψ,ok,fun x => (truth x.val (sub _ x.property)).trans ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩⟩
  · dsimp only
    intro rel χ hc A
    obtain ⟨raw,ty,see,cuts⟩ := decode hc
    obtain ⟨_,_,_,sets⟩ := represented_projection hM parentZF pres d quot qf proj one twoS u rel ty (CheckerUnaryQuery.Accepted hM s χ) see cuts
    obtain ⟨U,bound⟩ := (sets A).2
    exact ⟨U,fun x xa yes => bound x xa ⟨x.property,yes⟩⟩

/-- For the assignment quantifier, the bounded graph in the projection rule
comes from the child cut and the ordinary update relation of L. -/
theorem PredicateProjections.assignment {w z E H T K B L J n one two pred f}
    (projections : PredicateProjections hM w z E H T K B L J)
    (nw : (V).mem n w) (s₁ : (V).SuccessorOf one n) (s₂ : (V).SuccessorOf two one)
    (typed : HenkinRebase.Typed (M := M) w two z pred) (fn : (V).IsSetFunctionFromTo I f w K)
    (A length : {t // (V).mem t L})
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L J ⟨A.val,A.property⟩) nativeZF)
    (child : (V).Domain → Prop) :
    let N := CodedConstructibleGround.onCode hM L J ⟨A.val,A.property⟩
    let H₀ := Project.FirstOrderSemantics.reduct N
    let next := fun (t y : (V).Domain) => ∃ (ht : (V).mem t L) (hy : (V).mem y L) (x : N.Carrier .set),
      SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zf) ⟨t,ht⟩ length x ⟨y,hy⟩
    NamedRelation hM w z E H T K n two pred f (fun t y => (V).mem y L ∧ next t y ∧ child y) →
    (∀ U : N.Carrier .set, ∃ C : N.Carrier .set, ∀ y : N.Carrier .set, H₀.mem y C ↔ H₀.mem y U ∧ child y.val) →
    ∃ D, (V).mem D L ∧ ∀ t, (V).mem t K → ((V).PairMember I t D B ↔
      (V).PairMember I t A.val B ∧ ∃ y, (V).mem y L ∧ next t y ∧ child y) := by
  dsimp only
  intro named cuts
  obtain ⟨D,dl,yes,_⟩ := projections nw s₁ s₂ typed fn A _ named (by
    dsimp only
    intro U
    obtain ⟨C,cut⟩ := cuts U
    obtain ⟨F,graph⟩ := ConstructibleAssignmentCode.transition_graph zf length A U C (fun y => child y.val) cut
    refine ⟨F,fun t y ta yu => (graph t y ta yu).trans (and_congr ?_ Iff.rfl)⟩
    exact ⟨fun ⟨x,h⟩ => ⟨t.property,y.property,x,h⟩,fun ⟨_,_,x,h⟩ => ⟨x,h⟩⟩)
  exact ⟨D,dl,yes⟩

def ForcingRows (w z c E A Q S P R : (V).Domain) (g : GroundData (V).Domain) :=
  ∃ ok : ∀ i, (V).mem (g.params i) g.carrier, ∃ zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF,
    ForcingConcreteSystem.Core zf (groundParameters g ok) ∧ Poset hM g P R ∧
    (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
      groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y S) Fin.elim0 φ) ∧
    ∀ width n, HenkinRebase.Typed (M := M) w width z n → ∃ Y, CheckerQuotient.MatrixHistory hM g w z width n E P R Y ∧
      rowAgrees hM g w z width n c E A Y

/-- For each class in the actual symmetric model choose its HS representative
and the original child-range times conditions in its own Jensen ground.
All checked filter applications use this single product. -/
theorem from_con (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ a, ¬ (V).mem a (v 1)) :
    ∃ K B E H T, ∃ g : GroundData (V).Domain, ∃ P R Q S c nameSpace classSpace,
      CodedConstructibleGround.Presentation hM K B g.carrier g.relation ∧
      GenericThrough.GroundFilter I K P R B (g.params 1) g.filter ∧
      (∀ A, (V).mem A K → ProgramRequests.Decides I P R g.filter (fun p => (V).PairMember I p A B)) ∧
      (∀ child C : {x // (V).mem x K}, ProgramRequests.Decides I P R g.filter (fun p => ∃ hp : (V).mem p K,
        YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureKuratowski.PairMember
          (CodedConstructibleGround.onCode hM K B ⟨child.val,child.property⟩) child ⟨p,hp⟩ C)) ∧
      GenericThrough.GroundFilter I g.carrier P R g.relation (g.params 1) g.filter ∧
      NamedQuotient hM g Q S ∧ SetTheory.Internal.Smdl_d I c Q S ∧
      (V).IsFunctionSpace I nameSpace (v 0) g.carrier ∧ (V).IsFunctionSpace I classSpace (v 0) Q ∧
      CollectionBounds hM (v 0) (v 1) E H T K B g.carrier ∧
      PredicateProjections hM (v 0) (v 1) E H T K B g.carrier g.relation ∧
      ForcingRows hM (v 0) (v 1) c nameSpace classSpace Q S P R g ∧
      (∃ one, (V).SuccessorOf one (v 1) ∧ ∃ hs : (V).mem (g.params 1) g.carrier,
        TraceAlgebra hM ⟨v 0,v 1,one,H,T,E,K,g.carrier,g.relation⟩ ⟨g.params 1,hs⟩) ∧
      (QuantifierCuts hM (v 0) (v 1) Q S c nameSpace classSpace g →
        ∀ b n, HenkinRebase.Typed (M := M) (v 0) b (v 1) n →
          SeparationAt hM (v 0) (v 1) b n Q S c nameSpace classSpace g) ∧
      (∀ width n, HenkinRebase.Typed (M := M) (v 0) width (v 1) n →
        ∃ Y, rowAgrees hM g (v 0) (v 1) width n c nameSpace classSpace Y ∧
          CompoundRows hM (v 0) (v 1) width n g c nameSpace classSpace Y ∧
          (∀ value, HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant value) (v 0) n →
            SeparationAt hM (v 0) (v 1) width n Q S c nameSpace classSpace g) ∧
          (∀ x, CheckerQuotient.NegationHead (M := M) (v 0) x n →
            SeparationAt hM (v 0) (v 1) width x Q S c nameSpace classSpace g →
            SeparationAt hM (v 0) (v 1) width n Q S c nameSpace classSpace g) ∧
          (∀ (eq : Bool) x y, CheckerAtomEvaluation.Head (M := M) eq (v 0) x y n →
            SeparationAt hM (v 0) (v 1) width n Q S c nameSpace classSpace g) ∧
          ∀ (kind : Fin 4) x y, HenkinBinary.Head (M := M) kind (v 0) x y n →
            SeparationAt hM (v 0) (v 1) width x Q S c nameSpace classSpace g →
            SeparationAt hM (v 0) (v 1) width y Q S c nameSpace classSpace g →
            SeparationAt hM (v 0) (v 1) width n Q S c nameSpace classSpace g) ∧
      ∀ A, (V).mem A Q → ∃ sigma : {a // (V).mem a g.carrier}, isHS hM g sigma.val ∧ isClass hM g sigma.val A ∧
        ∃ cond : {a // (V).mem a g.carrier}, cond.val = g.params 33 ∧
        let N := CodedConstructibleGround.onCode hM g.carrier g.relation ⟨sigma.val,sigma.property⟩
        let baseVals : Fin 2 → N.Carrier .set := Fin.cases sigma (fun _ => cond)
        ∃ family children product : N.Carrier .set, Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
          (Fin.lastCases product (Fin.lastCases children (Fin.lastCases family baseVals)))
          (ForcingSchemaSeparation.candidates 0 1 2 3 4) ∧ CheckerFilterEntries.Entries hM K B g sigma.val product.val ∧
          AssignedFilters hM (v 0) (v 1) E H T K B g.carrier product.val ∧
          TargetFilters hM (v 0) (v 1) E H T K B g P R c nameSpace classSpace sigma.val product.val := by
  obtain ⟨K,B,J,ne,zf,index,diagram,g,params,groundZF,core,P,R,nameSpace,pairs,Q,S,c,classSpace,_,_,parentFilter,pres,poset,generic,ns,domain,model,cs,_,_,seed,_,named,standard,codes⟩ :=
    HenkinForcingModel.with_parent hM v con ow ez
  obtain ⟨_,F,path,H,T,_,names,E,rel,qf,initial,label,d,quot⟩ := diagram
  have rows (width n) (typed : HenkinRebase.Typed (M := M) (v 0) width (v 1) n) :
      ∃ Y, CheckerQuotient.MatrixHistory hM g (v 0) (v 1) width n nameSpace P R Y ∧
        rowAgrees hM g (v 0) (v 1) width n c nameSpace classSpace Y := by
    exact CheckerQuotient.matrix_at_conditions hM ow ez typed g model cs seed domain codes
  have comparison (f j) (nf : HenkinAssignment.Num (M := M) 42 f) (nj : HenkinAssignment.Num (M := M) 41 j) :
      ComparisonModel hM ⟨g,v 0,v 1,E,H,T,P,R,nameSpace,pairs,f,j⟩ := by
    refine ⟨F,path,names,rel,K,B,ne,d,qf,quot,zf,pres,params,groundZF,core,poset,ns,domain,?_,?_,nf,nj⟩
    · exact CheckerRowDensity.quotients_through hM (groundEnv (M := M) g) groundSlots params groundZF core
        (ForcingSeparationTrace.source_omega hM v 0 ow) index (fun x hx => ((pres.1 x).mp hx).1)
        (fun x hx y hy => ⟨fun e => ((pres.2 x y).mp e).2.2,fun e => (pres.2 x y).mpr ⟨hx,hy,e⟩⟩) poset ns domain
    · intro b n ty
      obtain ⟨Y,row,_⟩ := rows b n ty
      exact ⟨Y,row⟩
  have preorder := poset_preorder hM params groundZF core poset
  have decide (A) (ha : (V).mem A K) := CheckerGroundDecisions.at_set hM zf pres params poset preorder parentFilter ⟨A,ha⟩
  have fiber := CheckerGroundDecisions.at_pairs hM zf pres params poset preorder parentFilter
  have atoms (b n) (ty : HenkinRebase.Typed (M := M) (v 0) b (v 1) n) (eq : Bool) (x y)
      (head : CheckerAtomEvaluation.Head (M := M) eq (v 0) x y n) :
      SeparationAt hM (v 0) (v 1) b n Q S c nameSpace classSpace g := by
    obtain ⟨_,history,read⟩ := rows b n ty
    exact atomic_separation hM params groundZF core poset generic ow named ns cs history read eq head
  have bounds : CollectionBounds hM (v 0) (v 1) E H T K B g.carrier := ground_bounds hM zf pres d quot qf initial label
  have proj : PredicateProjections hM (v 0) (v 1) E H T K B g.carrier g.relation :=
    project_predicates hM zf pres d quot qf initial label bounds
  have hw := ForcingSeparationTrace.source_omega hM v 0 ow
  obtain ⟨one,s₁,ow₁⟩ := hw.1.2 (v 1) d.zero_mem
  obtain ⟨two,s₂,_⟩ := hw.1.2 one ow₁
  refine ⟨K,B,E,H,T,g,P,R,Q,S,c,nameSpace,classSpace,pres,parentFilter,decide,fiber,generic,named,model,ns,cs,
    bounds,proj,⟨params,groundZF,core,poset,standard,rows⟩,
    ⟨one,s₁,params 1,trace_algebra hM ⟨v 0,v 1,one,H,T,E,K,g.carrier,g.relation⟩ d quot qf initial label s₁ s₂ zf pres proj _⟩,?_,?_,?_⟩
  · exact separation_by_heads hM ow (fun _ _ ty bit head => constant_separation hM bit ow ez ty head model cs standard)
      atoms (fun _ _ ty _ head => negation_separation hM ow ez ty head model cs standard)
      (fun _ _ ty k _ _ head => binary_separation hM k ow ez ty head model cs standard)
  · intro width n typed
    obtain ⟨Y,history,read⟩ := rows width n typed
    exact ⟨Y,read,compound_rows hM ow ez typed model named ns cs (fun b k tk => by
      obtain ⟨C,_,atC⟩ := rows b k tk
      exact ⟨C,atC⟩) read,(fun value head => constant_separation hM value ow ez typed head model cs standard),
      (fun _ head => negation_separation hM ow ez typed head model cs standard),(fun eq _ _ head =>
        atomic_separation hM params groundZF core poset generic ow named ns cs history read eq head),
      fun kind _ _ head => binary_separation hM kind ow ez typed head model cs standard⟩
  intro A hA
  obtain ⟨sigma,hs,sym,rep⟩ := (named.carrier A).mp hA
  let N := CodedConstructibleGround.onCode hM g.carrier g.relation ⟨sigma,hs⟩
  have zfL : FirstOrder.Theory.Models N nativeZF := fun p hp =>
    (CodedConstructibleGround.same_L hM zf pres p).mp (ConstructibleSource.model_zf zf p hp)
  have condEdge := ((poset.1 _).mp (generic.2.1 _ generic.1)).2
  let cond : N.Carrier .set := ⟨g.params 33,((pres.2 _ _).mp condEdge).2.1⟩
  let baseVals : Fin 2 → N.Carrier .set := Fin.cases ⟨sigma,hs⟩ (fun _ => cond)
  have spec := (GodelDefOutput.close_semantics (Project.FirstOrderSemantics.reduct N).mem _).mp
    ((Translation.realizes_sentence N _).mp (ForcingSchemaSeparation.candidates_kernel.semantically_entails N zfL))
  obtain ⟨family,children,product,hp⟩ := spec baseVals
  let coords : Fin 5 → N.Carrier .set := Fin.lastCases product (Fin.lastCases children (Fin.lastCases family baseVals))
  have checked (C) := CheckerFilterEntries.from_product hM params zf pres ⟨sigma,hs⟩ sym groundZF coords rfl rfl hp (S := C)
  refine ⟨⟨sigma,hs⟩,sym,rep,cond,rfl,family,children,product,hp,checked product.val (fun _ _ h => h),?_⟩
  suffices applied : AssignedFilters hM (v 0) (v 1) E H T K B g.carrier product.val from
    ⟨applied,target_filters hM ow ez params hs zf pres poset ns (fun x hx => ((pres.1 x).mp hx).1) groundZF core sym product.property
      (CheckerFilterEntries.covers_from_product hM ⟨sigma,hs⟩ coords rfl rfl hp) checked d quot qf initial label rows comparison applied⟩
  apply assign_filters hM d quot qf initial label zf pres product.property
  intro m env a hw hz chain typed table nil
  obtain ⟨e,keep,row⟩ := CheckerGroundInstance.read hM env a (hw.symm ▸ ow) (hz.symm ▸ ez)
    chain (hw.symm ▸ hz.symm ▸ typed) table nil
  let ground := CheckerGroundInstance.instanceOf (M := M) row
  have ew := (keep a.w).trans hw
  have ze := (keep a.z).trans hz
  have filtered := separation_at_element hM e ground (ew.symm ▸ ze.symm ▸ d) quot
    (ew.symm ▸ qf) (ze.symm ▸ initial) (ze.symm ▸ label) ((pres.1 _).mp product.property).1
  refine ⟨e,keep,row,?_⟩
  simpa only [ground,CheckerGroundInstance.instanceOf,CheckerGroundInstance.Input.map,keep,hw,hz] using filtered

def GroundPoints (w z H T E K stage W : (V).Domain) (xs : Fin 3 → (V).Domain) :=
  ∃ member product point one,
  Value (M := M) (ForcingCollectionPoint.leftOf pointEquation) w xs member ∧
  Value (M := M) (ForcingCollectionPoint.leftOf (ForcingCollectionPoint.rightOf pointEquation)) w xs product ∧
  HenkinExistential.Quantified (M := M) true w point W ∧ (V).SuccessorOf one z ∧
  ∀ candidate, (V).mem candidate K → ∃ B t U instanceCode, Reached hM H B ∧
    (V).PairMember I candidate candidate E ∧ NameTerm (M := M) w candidate B t ∧
    HenkinRebase.Rebased hM w one stage point B U ∧ Inst (M := M) w z B one t U instanceCode ∧
    (V).PairMember I B instanceCode T ∧ ∃ ops left parent pred both,
      CheckerPointOpening.run hM w ops member left ∧ CheckerPointOpening.run hM w ops product parent ∧
      CheckerPointOpening.run hM w ops (xs 0) pred ∧
      HenkinBinary.Head (M := M) 3 w left both instanceCode ∧ HenkinBinary.Head (M := M) 0 w parent pred both ∧
      ((V).PairMember I B left T ↔ (V).PairMember I B parent T ∧ (V).PairMember I B pred T)

private theorem ground_points {w z F H P T X E R K B b stage equation child one term U W}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rs : Reached hM H stage)
    {A f C g S₁ S₂ xs} (nat : ∀ i, (V).mem (xs i) w) (graph : Value (M := M) filteredEquation w xs equation)
    (mixed : HenkinAssignment.Mixed (M := M) w S₁ S₂ A f C g equation child)
    (ty : HenkinRebase.Typed (M := M) w one b child) (su : (V).SuccessorOf one z)
    (reb : HenkinRebase.Rebased hM w one b child stage U) (inst : Inst (M := M) w z stage one term U W)
    (hit : (V).PairMember I stage W T) : GroundPoints hM w z H T E K stage W xs := by
  obtain ⟨point,head,gp⟩ := equation_point hM d.omega nat graph
  obtain ⟨member,product,both,hi,ha,gm,gprod⟩ := source_point hM d.omega nat gp
  obtain ⟨x,A₁,C₁,L₁,R₁,hx,_,m₁⟩ := HenkinMixedHeads.universal hM d.omega head mixed
  obtain ⟨two,st⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) one
  have tx := HenkinQuotientTruth.quantified_body_type hM true d.omega st hx ty
  obtain ⟨u,r₂,hu⟩ := HenkinQuantifier.rebase_quantifier hM true d.omega st tx ty hx reb
  obtain ⟨_,_,_,_,mx⟩ := HenkinOpeningFrame.root hM d.omega d.zero inst
  obtain ⟨p,A₃,C₃,L₃,R₃,hp,_,m₃⟩ := HenkinMixedHeads.universal hM d.omega hu mx
  have tw := HenkinMixedHeads.typed mx
  have tp := HenkinQuotientTruth.quantified_body_type hM true d.omega su hp tw
  refine ⟨member,product,p,one,gm,gprod,hp,su,?_⟩
  intro candidate hc
  obtain ⟨B',t,u',out,rb,rc,nt,r₄,ins,atOut⟩ := HenkinQuotientTruth.universal_at_element hM d quot qf rs su tp tw hp hit hc
  obtain ⟨_,L₅,R₅,_,m₅⟩ := HenkinOpeningFrame.root hM d.omega d.zero ins
  let ops : List (Operation (V).Domain) := [.mixed L₁ R₁ A₁ f C₁ g,.rebase two b stage,
    .mixed L₃ R₃ A₃ stage C₃ stage,.rebase one stage B',.mixed L₅ R₅ one B' z B']
  have path : CheckerPointOpening.run hM w ops point out := ⟨x,m₁,u,r₂,p,m₃,u',r₄,out,m₅,rfl⟩
  obtain ⟨left,both',root,leftPath,bothPath⟩ := CheckerPointOpening.binary hM 3 d.omega d.zero hi ops path
  obtain ⟨parent,pred,conj,prodPath,predPath⟩ := CheckerPointOpening.binary hM 0 d.omega d.zero ha ops bothPath
  have to_ := HenkinMixedHeads.typed m₅
  obtain ⟨tl,tb⟩ := binary_types hM 3 d.omega root to_
  obtain ⟨ta,tpr⟩ := binary_types hM 0 d.omega conj tb
  exact ⟨B',t,u',out,rb,rc,nt,r₄,ins,atOut,ops,left,parent,pred,both',leftPath,prodPath,predPath,root,conj,
    membership_equation hM d rb tl ta tpr tb to_ conj root atOut⟩

/-- The actual checked Separation application at the product yields an element
of the Henkin ground. Its witnessed equation has the very substituted matrix
of this application, including for internally nonstandard parameters. -/
theorem filtered_ground_witness {m} (v : Fin m → (V).Domain)
    {w z j b nil args raw q guard count pred full D groundNil : Fin m} {scopes form}
    (p : ProductApplication (SourceInterpretation.valuation (V).mem v)
      w z j b nil args raw q guard count pred full D groundNil scopes form)
    {F H P T X E R K B base seed}
    (d : Data hM (v w) (v z) F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) (v w) F)
    (initial : (V).PairMember I (v z) base H) (label : HenkinTrajectory.Label (M := M) base (v z) (v z) seed) :
    ∃ equation child one C name stage term U W,
      let e := Fin.lastCases (motive := fun _ => (V).Domain) equation v
      let u := Fin.lastCases (motive := fun _ => (V).Domain) child e
      Source.Formula.Realize (V).mem e (HornExprSyntax.graph filteredEquation w.castSucc
        (fun i => (ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy i).castSucc) (Fin.last m)) ∧
      Source.Formula.Realize (V).mem u (SyntaxMixedFormulaRecursiveSyntax.check true w.castSucc.castSucc
        (Fin.last m).castSucc p.table.castSucc.castSucc (p.groundImages 9).castSucc.castSucc
        p.arity.castSucc.castSucc z.castSucc.castSucc z.castSucc.castSucc p.scope.castSucc.castSucc (Fin.last (m+1))) ∧
      (V).SuccessorOf one (v z) ∧ (V).mem C K ∧ (V).PairMember I name C E ∧ Reached hM H stage ∧
      NameTerm (M := M) (v w) name stage term ∧ HenkinRebase.Rebased hM (v w) one (v p.scope) child stage U ∧
      Inst (M := M) (v w) (v z) stage one term U W ∧ (V).PairMember I stage W T ∧
      GroundPoints hM (v w) (v z) H T E K stage W (v ∘ ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy) := by
  let zf := SourceInterpretation.zf hM v
  have omega := (ConstructibleParameters.omega_at _ v w).mpr d.omega
  let slots := ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy
  obtain ⟨equation,_,graph⟩ := SourceInterpretation.read v
    (HornExprExistence.exists_value zf filteredEquation w slots (.hyp omega) p.equation_inputs)
  let e := Fin.lastCases (motive := fun _ => (V).Domain) equation v
  let zf₁ := SourceInterpretation.zf hM e
  have move {A : Source.Formula m} (h : Source.Derives (SourceInterpretation.valuation (V).mem v) A) :
      Source.Derives (SourceInterpretation.valuation (V).mem e) (A.rename Fin.castSucc) := by
    apply Source.Derives.hyp
    simpa only [DefinableMinimaChoice.realize_rename,e,Fin.lastCases_castSucc] using SourceInterpretation.read v h
  have env := SyntaxRenameQuerySyntax.of_eq (HornExprSyntax.environmentNat_rename _ _ _ Fin.castSucc) (move p.equation_inputs)
  have parent := SyntaxRenameQuerySyntax.of_eq (HornExprSyntax.graph_rename _ _ _ _ Fin.castSucc) (move p.template)
  have shape : ForcingSchemaSeparation.separationParentBody = .node (.literal 10) [filteredEquation] := rfl
  rw [shape] at parent
  have hw := SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename w Fin.castSucc)
    (move (Source.Derives.hyp omega))
  have head := Source.Derives.impE (Source.Derives.conjL (HornExprConstructor.constructor_iff zf₁ 1 10
    (fun _ => filteredEquation) w.castSucc p.body.castSucc (Fin.castSucc ∘ slots) (fun _ => Fin.last m)
    hw env (fun _ => .hyp graph))) parent
  have query := SyntaxRenameQuerySyntax.of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ Fin.castSucc) (move p.query)
  obtain ⟨child,atChild,actual⟩ := SourceInterpretation.read e
    (ForcingMixedUnary.single_output zf₁ 10 true (Or.inr (Or.inr ⟨rfl,rfl⟩)) _ _ _ _ _ _ _ _ _ _ hw head query)
  let u := Fin.lastCases (motive := fun _ => (V).Domain) child e
  have binder : HenkinExistential.Head (M := M) (v w) child (v p.result) := by
    simpa only [u,e,Fin.lastCases_last,Fin.lastCases_castSucc] using
      (HenkinExistential.head_at u w.castSucc.castSucc (Fin.last (m+1)) p.result.castSucc.castSucc).mp atChild
  have typed := (HenkinRebase.typed_at v w z p.scope p.result).mp
    (SourceInterpretation.read v (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ p.query))
  have reach := HenkinGroundTruth.all_scopes hM d qf initial label (v p.scope) (HenkinRebase.natural_fields hM typed).1
  have hit := provable hM d reach typed ((HenkinAssignment.proven_at v w z p.scope p.result).mp (SourceInterpretation.read v p.proof))
  obtain ⟨one,succ⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) (v z)
  have ct := HenkinQuotientTruth.quantified_body_type hM false d.omega succ binder typed
  obtain ⟨name,stage,term,U,W,hn,rs,nt,reb,ins,yes⟩ := (iff_named hM d qf reach succ ct typed binder).mp hit
  obtain ⟨C,hC,edge,minimal⟩ := HenkinQuotient.minimum hM d hn
  refine ⟨equation,child,one,C,name,stage,term,U,W,graph,actual,succ,(quot.names C).mpr ⟨hC,minimal⟩,
    edge,rs,nt,reb,ins,yes,?_⟩
  have nat (i : Fin 3) : (V).mem (v (slots i)) (v w) :=
    SourceInterpretation.read v (HornExprSyntax.environmentNat_at w slots p.equation_inputs i)
  have gval := (CheckerPointOpening.value_at e filteredEquation w.castSucc (Fin.castSucc ∘ slots) (Fin.last m)).mp graph
  have same : e ∘ (Fin.castSucc ∘ slots) = v ∘ slots := by
    funext i
    simp only [e,Function.comp_apply,Fin.lastCases_castSucc]
  rw [same] at gval
  obtain ⟨_,_,_,_,_,mx⟩ := (HenkinMixedHeads.advanced_at u w.castSucc.castSucc (Fin.last m).castSucc
    p.table.castSucc.castSucc (p.groundImages 9).castSucc.castSucc p.arity.castSucc.castSucc z.castSucc.castSucc
    z.castSucc.castSucc p.scope.castSucc.castSucc (Fin.last (m+1))).mp actual
  simp only [u,e,Fin.lastCases_last,Fin.lastCases_castSucc] at gval mx
  exact ground_points hM d quot qf rs nat gval mx ct succ reb ins yes

end GroundWitness
end PPAC.Migration.CheckerSeparation
