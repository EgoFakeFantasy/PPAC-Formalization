import PPAC.Migration.SymmetricQuotient
import PPAC.Migration.ConstructibleSource

namespace PPAC.Migration.CodedConstructibleGround
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pairs := PureKuratowskiProject.convention

def inL {n} (X R x : Fin n) := readGround X R (fun _ => x) ConstructibleSource.domain

@[simp] theorem inL_closed {n} (X R x : Fin n) : (inL X R x).FreeClosed := readGround_closed ..

def Belongs (X R x : (V).Domain) := groundValue (fun y => (V).mem y X)
  (fun a b => (V).PairMember I a b R) (fun _ => x) ConstructibleSource.domain

theorem inL_at {n} (env : Env V n) (X R x : Fin n) :
    Project.Formula.satisfies env (inL X R x) ↔ Belongs hM (env.bound X) (env.bound R) (env.bound x) :=
  readGround_correct hM env X R _ _

/-- The carrier is cut out by the original Jensen formula in the coded
ground. Its membership graph restricts the ground's own relation. -/
def Presentation (X R L E : (V).Domain) :=
  (∀ a, (V).mem a L ↔ (V).mem a X ∧ Belongs hM X R a) ∧
  ∀ a b, (V).PairMember I a b E ↔ (V).mem a L ∧ (V).mem b L ∧ (V).PairMember I a b R

theorem build {n} (env : Env V n) (X R : Fin n) {w J : (V).Domain}
    (index : (V).IsSetInjectionFromTo I J (env.bound X) w)
    (inhabited : ∃ x, (V).mem x (env.bound X) ∧ Belongs hM (env.bound X) (env.bound R) x) :
    ∃ L E c K, SetTheory.Internal.Smdl_d I c L E ∧
      (V).IsSetInjectionFromTo I K L w ∧ Presentation hM (env.bound X) (env.bound R) L E := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let test : Project.UnarySchema n := ⟨inL X.succ R.succ 0, inL_closed ..⟩
  obtain ⟨L,sep⟩ := ZF.separation_exists_d zf test env (env.bound X)
  have carrier (a) : (V).mem a L ↔ (V).mem a (env.bound X) ∧ Belongs hM (env.bound X) (env.bound R) a :=
    (sep a).trans (and_congr Iff.rfl (inL_at hM (env.push a) X.succ R.succ 0))
  obtain ⟨x,hx⟩ := inhabited
  let edge : Project.BinarySchema n := ⟨Project.Formula.orderedPairMem pairs (.bound 1) .newest (.bound R.succ.succ),
    Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl⟩
  obtain ⟨c,E,model,edges⟩ := SetTheory.Internal.smdl_exists_l I zf edge env ⟨x,(carrier x).mpr hx⟩
  obtain ⟨K,res⟩ := ZF.exists_restriction zf I J L
  have cut : (V).MemberSubset L (env.bound X) := fun a ha => ((carrier a).mp ha).1
  refine ⟨L,E,c,K,model,⟨res.isSetFunctionFromTo index.1 cut,fun a b j ha hb =>
    index.2 a b j (((res.2 a j).mp ha).2) (((res.2 b j).mp hb).2)⟩,carrier,?_⟩
  intro a b
  exact (edges a b).trans (and_congr Iff.rfl (and_congr Iff.rfl
    (Project.Formula.satisfies_orderedPairMem_iff I ((env.push a).push b) _ _ _)))

def presentationAt {n} (X R L E : Fin n) : Project.Formula 1 n := .conj
  (.forallE (.iff (.mem .newest (.bound L.succ)) (.conj (.mem .newest (.bound X.succ)) (inL X.succ R.succ 0))))
  (.forallE (.forallE (.iff (Project.Formula.orderedPairMem pairs (.bound 1) .newest (.bound E.succ.succ))
    (.conj (.mem (.bound 1) (.bound L.succ.succ)) (.conj (.mem .newest (.bound L.succ.succ))
      (Project.Formula.orderedPairMem pairs (.bound 1) .newest (.bound R.succ.succ)))))))

derive_free_closed presentationAt

theorem presentation_at {n} (env : Env V n) (X R L E : Fin n) :
    Project.Formula.satisfies env (presentationAt X R L E) ↔
      Presentation hM (env.bound X) (env.bound R) (env.bound L) (env.bound E) := by
  simp only [presentationAt,Presentation,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_orderedPairMem_iff I,
    inL_at hM]
  rfl

def sentence : Project.Sentence where
  formula := Project.Formula.forallClosure 4
    (.imp (Project.Formula.isInjectionFromTo pairs (.bound 2) (.bound 0) (.bound 3))
      (.imp (Project.Formula.existsMem (.bound 0) (inL 1 2 0))
        (.existsE (.existsE (.existsE (.existsE
          (.conj (SetTheory.Internal.smdl_m (𝒞 := pairs) (.bound 1) (.bound 3) (.bound 2))
            (.conj (Project.Formula.isInjectionFromTo pairs (.bound 0) (.bound 3) (.bound 7))
              (presentationAt 4 5 3 2)))))))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Project.Formula.isInjectionFromTo]

theorem kernel_certificate : FirstOrder.Derives nativeZF [] (Project.fo_sentence sentence) := by
  apply ModelTransfer.derives
  intro M hM
  have zf := ModelTransfer.project_models_iff.mp hM
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) sentence]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  simp only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_isInjectionFromTo_iff
    (KuratowskiZF.interpretation hM) zf.1,Project.Formula.satisfies_existsMem_iff,inL_at hM,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    SetTheory.Internal.smdl_sat_l (KuratowskiZF.interpretation hM),presentation_at hM]
  exact build hM (⟨bound,free⟩ : Env (Project.FirstOrderSemantics.reduct M) 4) 0 1

private def bare (X R : (V).Domain) : GroundData (V).Domain := ⟨X,R,X,fun _ => X⟩

abbrev onCode (X R : (V).Domain) (ne : ∃ x, (V).mem x X) := codedGround hM (bare X R) ne

theorem domain_agrees {X R : (V).Domain} {ne} (zf : Theory.Models (onCode hM X R ne) nativeZF)
    (x : {a // (V).mem a X}) :
    Belongs hM X R x.val ↔ InnerModel.L_d (M := Project.FirstOrderSemantics.reduct (onCode hM X R ne)) x :=
  (valueOnCarrier (fun a => (V).mem a X) (fun a b => (V).PairMember I a b R)
    (fun _ => x) ConstructibleSource.domain).trans (ConstructibleSource.domain_correct zf x)

/-- Bijection of pure membership structures transports every source formula,
including open formulas evaluated at corresponding assignments. -/
private theorem realizes_map {A B : Type u} (E : A → A → Prop) (F : B → B → Prop) (f : A → B)
    (inj : ∀ a b, f a = f b → a = b) (onto : ∀ b, ∃ a, f a = b)
    (edges : ∀ a b, E a b ↔ F (f a) (f b)) {n} (v : Fin n → A) (p : Source.Formula n) :
    Source.Formula.Realize E v p ↔ Source.Formula.Realize F (fun i => f (v i)) p := by
  induction p with
  | bot => rfl
  | equal x y => exact ⟨congrArg f,inj _ _⟩
  | mem x y => exact edges _ _
  | imp p q ih jh | conj p q ih jh | disj p q ih jh =>
    simp only [Source.Formula.Realize,ih,jh]
  | all p ih =>
    constructor
    · intro holds b
      obtain ⟨a,rfl⟩ := onto b
      simpa only [mapLast] using (ih (appendValue a v)).mp (holds a)
    · intro holds a
      apply (ih (appendValue a v)).mpr
      simpa only [mapLast] using holds (f a)
  | ex p ih =>
    constructor
    · rintro ⟨a,h⟩
      exact ⟨f a,by simpa only [mapLast] using (ih (appendValue a v)).mp h⟩
    · rintro ⟨b,h⟩
      obtain ⟨a,rfl⟩ := onto b
      exact ⟨a,(ih (appendValue a v)).mpr (by simpa only [mapLast] using h)⟩

private theorem read_sentence (N : FirstOrder.Structure.{0,0,0,u} ℒ) (p : FirstOrder.Sentence ℒ) :
    p.TrueIn N ↔ Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem Fin.elim0 (Reverse.sentence p) := by
  let T : FirstOrder.Theory ℒ := fun _ => False
  have empty : Theory.Models N T := fun _ hp => False.elim hp
  have norm := (Reverse.sentence_equivalent (T := T) (Γ := []) p).sound empty
    FirstOrder.Env.empty (by intro q hq; cases hq)
  exact norm.trans (Translation.realizes_sentence N _)

/-- Inclusion of the coded Jensen carrier into its actual coded parent. -/
def inParent {X R L E : (V).Domain} (code : Presentation hM X R L E) (x : {a // (V).mem a L}) :
    {a // (V).mem a X} := ⟨x.val,((code.1 _).mp x.property).1⟩

/-- Read an open relativized formula at the same actual members in the
parent and in its coded Jensen ground. -/
theorem relative_at {X R L E : (V).Domain} {neX neL} (zf : Theory.Models (onCode hM X R neX) nativeZF)
    (code : Presentation hM X R L E) {n} (v : Fin n → {a // (V).mem a L}) (p : Source.Formula n) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct (onCode hM X R neX)).mem (inParent hM code ∘ v)
        (Relativization.formula ConstructibleSource.domain p) ↔
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct (onCode hM L E neL)).mem v p := by
  let A := ConstructibleSource.model zf
  let B := onCode hM L E neL
  let f (a : A.Carrier .set) : B.Carrier .set :=
    ⟨a.val.val,(code.1 a.val.val).mpr ⟨a.val.property,(domain_agrees hM zf a.val).mpr a.property⟩⟩
  have onto (b : B.Carrier .set) : ∃ a, f a = b := by
    obtain ⟨hx,hl⟩ := (code.1 b.val).mp b.property
    let x : (onCode hM X R neX).Carrier .set := ⟨b.val,hx⟩
    exact ⟨⟨x,(domain_agrees hM zf x).mp hl⟩,Subtype.ext rfl⟩
  have edges (a b : A.Carrier .set) : (Project.FirstOrderSemantics.reduct A).mem a b ↔
      (Project.FirstOrderSemantics.reduct B).mem (f a) (f b) :=
    ⟨fun h => (code.2 a.val.val b.val.val).mpr ⟨(f a).property,(f b).property,h⟩,
     fun h => ((code.2 a.val.val b.val.val).mp h).2.2⟩
  have inject (a b : A.Carrier .set) (eq : f a = f b) : a = b := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : B.Carrier .set => x.val) eq
  let values (i : Fin n) : A.Carrier .set :=
    ⟨inParent hM code (v i),(domain_agrees hM zf _).mp (((code.1 _).mp (v i).property).2)⟩
  exact (ConstructibleSource.relative_realize zf p values).trans (realizes_map _ _ f inject onto edges values p)

/-- All sentences in the actual Jensen model have exactly the same truth in
this single set presentation, also for a nontransitive parent code. -/
theorem same_L {X R L E : (V).Domain} {neX neL} (zf : Theory.Models (onCode hM X R neX) nativeZF)
    (code : Presentation hM X R L E) (p : FirstOrder.Sentence ℒ) :
    p.TrueIn (ConstructibleSource.model zf) ↔ p.TrueIn (onCode hM L E neL) := by
  let A := ConstructibleSource.model zf
  let B := onCode hM L E neL
  have mapped := relative_at hM (neL := neL) zf code Fin.elim0 (Reverse.sentence p)
  have read := ConstructibleSource.relative_realize zf (Reverse.sentence p) Fin.elim0
  have same : (fun i : Fin 0 => (Fin.elim0 i : A.Carrier .set).val) =
      inParent hM code ∘ (Fin.elim0 : Fin 0 → B.Carrier .set) := funext (fun i => Fin.elim0 i)
  rw [same] at read
  exact (read_sentence A p).trans (read.symm.trans (mapped.trans (read_sentence B p).symm))

theorem from_coded_ZF {n} (env : Env V n) (X R : Fin n) {w J : (V).Domain} {ne}
    (zf : Theory.Models (onCode hM (env.bound X) (env.bound R) ne) nativeZF)
    (index : (V).IsSetInjectionFromTo I J (env.bound X) w) :
    ∃ L E c K, ∃ model : SetTheory.Internal.Smdl_d I c L E,
      (V).IsSetInjectionFromTo I K L w ∧ Presentation hM (env.bound X) (env.bound R) L E ∧
      (∀ p : FirstOrder.Sentence ℒ, p.TrueIn (ConstructibleSource.model zf) ↔
        p.TrueIn (onCode hM L E model.2.1)) ∧
      Theory.Models (onCode hM L E model.2.1) (Project.fo_theory SetTheory.ZFC) := by
  obtain ⟨a⟩ := (ConstructibleSource.model zf).nonempty .set
  have hx := (domain_agrees hM zf a.val).mpr a.property
  obtain ⟨L,E,c,K,model,idx,code⟩ := build hM env X R index ⟨a.val.val,a.val.property,hx⟩
  have same := same_L hM (neL := model.2.1) zf code
  exact ⟨L,E,c,K,model,idx,code,same,fun p hp => (same p).mp (ConstructibleSource.model_zfc zf p hp)⟩

end PPAC.Migration.CodedConstructibleGround
