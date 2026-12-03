import PPAC.Migration.HenkinSchedule
import PPAC.Migration.HenkinStep
import PPAC.Migration.HenkinRebase
import PPAC.Migration.HenkinConsequence
import PPAC.Migration.GenericThrough
import PPAC.Migration.ExistingCardinalBounds

namespace PPAC.Migration.HenkinTrajectory
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pair := PureKuratowskiProject.convention

private def cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:65 " ::: " => cons
private theorem map_cons {α β : Type} (f : α → β) {n} (x : α) (xs : Fin n → α) :
    (fun j => f ((x ::: xs) j)) = (f x ::: (fun j => f (xs j))) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j
private theorem map_nil {α β : Type} (f : α → β) : (fun j => f (Fin.elim0 j)) = (Fin.elim0 : Fin 0 → β) :=
  funext (fun j => j.elim0)

def Consistent (w z b D F : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: z ::: b ::: D ::: F ::: Fin.elim0) (HenkinConditions.consistent 0 1 2 3 4)

def Record (w z b D A F B G : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: Fin.elim0) (HenkinStep.record 0 1 2 3 4 5 6 7)

def Event (w pad origin p key tick : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: pad ::: origin ::: p ::: key ::: tick ::: Fin.elim0) (HenkinSchedule.event 0 1 2 3 4 5)

def State (w z b D F : (V).Domain) := HenkinRebase.Typed (M := M) w z b D ∧ Consistent (M := M) w z b D F

theorem cons_at {n} (v : Fin n → (V).Domain) (w z b D F : Fin n) :
    Source.Formula.Realize (V).mem v (HenkinConditions.consistent w z b D F) ↔ Consistent (M := M) (v w) (v z) (v b) (v D) (v F) := by
  have eq := HenkinConditions.consistent_rename (0 : Fin 5) 1 2 3 4 (w ::: z ::: b ::: D ::: F ::: Fin.elim0)
  change _ = HenkinConditions.consistent w z b D F at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [map_cons,map_nil,Consistent]

theorem record_at {n} (v : Fin n → (V).Domain) (w z b D A F B G : Fin n) :
    Source.Formula.Realize (V).mem v (HenkinStep.record w z b D A F B G) ↔
      Record (M := M) (v w) (v z) (v b) (v D) (v A) (v F) (v B) (v G) := by
  let ρ := w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: Fin.elim0
  have eq := HenkinStep.record_move (0 : Fin 8) 1 2 3 4 5 6 7 ρ
  change _ = HenkinStep.record w z b D A F B G at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [ρ,map_cons,map_nil,Record]

private theorem event_at {n} (v : Fin n → (V).Domain) (w pad origin p key tick : Fin n) :
    Source.Formula.Realize (V).mem v (HenkinSchedule.event w pad origin p key tick) ↔
      Event (M := M) (v w) (v pad) (v origin) (v p) (v key) (v tick) := by
  let ρ := w ::: pad ::: origin ::: p ::: key ::: tick ::: Fin.elim0
  have eq := HenkinSchedule.move_event (0 : Fin 6) 1 2 3 4 5 ρ
  change _ = HenkinSchedule.event w pad origin p key tick at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [ρ,map_cons,map_nil,Event]

def QuotedFalse (w F : (V).Domain) := Source.Formula.Realize (V).mem (w ::: F ::: Fin.elim0)
  (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 1)

theorem quote_at {n} (v : Fin n → (V).Domain) (w F : Fin n) :
    Source.Formula.Realize (V).mem v (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F) ↔
      QuotedFalse (M := M) (v w) (v F) := by
  have eq := PureQuotationSyntax.formula_rename (.falsum : PureSyntaxQuotation.Fm [] []) (0 : Fin 2) 1 (w ::: F ::: Fin.elim0)
  change _ = PureQuotationSyntax.formula _ w F at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [map_cons,map_nil,QuotedFalse]

attribute [local irreducible] HenkinStep.record HenkinConditions.consistent FormulaCodeSyntax.formulaCode
  SyntaxLogicalSyntax.binaryCode PureQuotationSyntax.formula

include hM
private def law : Source.Formula 6 :=
  (OmegaSyntax.omega 0).imp ((OmegaSyntax.empty 1).imp ((FormulaCodeSyntax.formulaCode 0 3 1 2).imp
    ((HenkinConditions.consistent 0 1 2 3 5).imp ((FormulaCodeSyntax.formulaCode 0 4 1 2).imp
      ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 5).imp (HenkinStep.outputs 0 1 2 3 4 5))))))

private theorem decide_at (v : Fin 6 → (V).Domain) : Source.Formula.Realize (V).mem v law :=
  (GodelDefOutput.close_semantics (V).mem law).mp ((Translation.realizes_sentence M _).mp
    (HenkinStep.kernel_certificate.semantically_entails M hM)) v

omit hM in
private theorem read_outputs {n} (v : Fin n → (V).Domain) (w z b D A F : Fin n)
    (h : Source.Formula.Realize (V).mem v (HenkinStep.outputs w z b D A F)) :
    ∃ B G, Record (M := M) (v w) (v z) (v b) (v D) (v A) (v F) B G := by
  open HornBinderSyntax in
    let R := HenkinStep.record (old 2 w) (old 2 z) (old 2 b) (old 2 D) (old 2 A) (old 2 F) (slot 2 0) (slot 2 1)
    obtain ⟨B,hB⟩ := HenkinRebase.read_ex (M := M) (v := v) (.ex R) h
    obtain ⟨G,hG⟩ := HenkinRebase.read_ex (M := M) R hB
    have read := (record_at _ (old 2 w) (old 2 z) (old 2 b) (old 2 D) (old 2 A) (old 2 F) (slot 2 0) (slot 2 1)).mp hG
    have s0 : slot (m := n) 2 0 = (Fin.last n).castSucc := rfl
    have s1 : slot (m := n) 2 1 = Fin.last (n+1) := rfl
    exact ⟨B,G,by simpa only [old,s0,s1,Fin.lastCases_last,Fin.lastCases_castSucc] using read⟩

private theorem decide {w z b D A F} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (qf : QuotedFalse (M := M) w F) (st : State (M := M) w z b D F)
    (typed : HenkinRebase.Typed (M := M) w z b A) : ∃ B G, Record (M := M) w z b D A F B G := by
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: D ::: A ::: F ::: Fin.elim0
  have cert := decide_at hM v
  unfold law at cert
  have h₁ := HenkinRebase.apply_imp (M := M) cert ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have e : Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) := by
    simp only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc]
    exact ez
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ e
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 2 3).mpr st.1)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((cons_at v 0 1 2 3 5).mpr st.2)
  have h₅ := HenkinRebase.apply_imp (M := M) h₄ ((HenkinRebase.typed_at v 0 1 2 4).mpr typed)
  have out := HenkinRebase.apply_imp (M := M) h₅ ((quote_at v 0 5).mpr qf)
  exact read_outputs v 0 1 2 3 4 5 out

omit hM in
private theorem state_of_record {w z b D A F B G} (r : Record (M := M) w z b D A F B G) :
    State (M := M) w z B G F := by
  let v : Fin 8 → (V).Domain := w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: Fin.elim0
  have raw := (record_at v 0 1 2 3 4 5 6 7).mpr r
  unfold HenkinStep.record at raw
  exact ⟨(HenkinRebase.typed_at v 0 1 6 7).mp raw.1,(cons_at v 0 1 6 7 5).mp raw.2.1⟩

def Ready (w z tick b A : (V).Domain) := ∃ pad origin p key, Event (M := M) w pad origin p key tick ∧
  HenkinRebase.Rebased hM w z origin p b A

private def ready_m {n} (w z tick b A : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE (.existsE
  (.conj (ProjectSyntax.encode id (HenkinSchedule.event w.succ.succ.succ.succ 3 2 1 0 tick.succ.succ.succ.succ))
    (HenkinRebase.rebase_m w.succ.succ.succ.succ z.succ.succ.succ.succ 2 1 b.succ.succ.succ.succ A.succ.succ.succ.succ)))))

omit hM in
@[simp] private theorem ready_closed {n} (w z tick b A : Fin n) : (ready_m w z tick b A).FreeClosed := by
  simp -implicitDefEqProofs [ready_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

private theorem ready_at {n} (v : Env V n) (w z tick b A : Fin n) :
    Project.Formula.satisfies v (ready_m w z tick b A) ↔ Ready hM (v.bound w) (v.bound z) (v.bound tick) (v.bound b) (v.bound A) := by
  simp only [ready_m,Ready,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),event_at,HenkinRebase.rebase_at hM]
  rfl

def Step (w z F tick b D B G : (V).Domain) :=
  ((¬ ∃ A, Ready hM w z tick b A) ∧ B = b ∧ G = D) ∨
  ∃ A, Ready hM w z tick b A ∧ Record (M := M) w z b D A F B G

private theorem next_exists {w z F b D} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (qf : QuotedFalse (M := M) w F) (st : State (M := M) w z b D F)
    (tick : (V).Domain) : ∃ B G, State (M := M) w z B G F ∧ Step hM w z F tick b D B G := by
  by_cases has : ∃ A, Ready hM w z tick b A
  · obtain ⟨A,hA⟩ := has
    have ⟨_,_,_,_,_,rebased⟩ := hA
    obtain ⟨B,G,r⟩ := decide hM ow ez qf st (HenkinRebase.rebased_typed hM rebased)
    exact ⟨B,G,state_of_record r,Or.inr ⟨A,hA,r⟩⟩
  · exact ⟨b,D,st,Or.inl ⟨has,rfl,rfl⟩⟩

private def state_m {n} (w z b D F : Fin n) : Project.Formula 1 n := .conj
  (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode w D z b))
  (ProjectSyntax.encode id (HenkinConditions.consistent w z b D F))

private def step_m {n} (w z F tick b D B G : Fin n) : Project.Formula 1 n := .disj
  (.conj (.neg (.existsE (ready_m w.succ z.succ tick.succ b.succ 0)))
    (.conj (Project.Formula.extensionalEq (.bound B) (.bound b)) (Project.Formula.extensionalEq (.bound G) (.bound D))))
  (.existsE (.conj (ready_m w.succ z.succ tick.succ b.succ 0)
    (ProjectSyntax.encode id (HenkinStep.record w.succ z.succ b.succ D.succ 0 F.succ B.succ G.succ))))

private theorem state_at {n} (v : Env V n) (w z b D F : Fin n) : Project.Formula.satisfies v (state_m w z b D F) ↔
    State (M := M) (v.bound w) (v.bound z) (v.bound b) (v.bound D) (v.bound F) := by
  simp only [state_m,State,Project.Formula.satisfies_conj_iff,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    HenkinRebase.typed_at,cons_at,id_eq]

private theorem step_at {n} (v : Env V n) (w z F tick b D B G : Fin n) : Project.Formula.satisfies v (step_m w z F tick b D B G) ↔
    Step hM (v.bound w) (v.bound z) (v.bound F) (v.bound tick) (v.bound b) (v.bound D) (v.bound B) (v.bound G) := by
  simp only [step_m,Step,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    ready_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),record_at]
  rfl

def Label (s i b D : (V).Domain) := ∃ c, PureKuratowski.Code M s i c ∧ PureKuratowski.Code M c b D

def label_m {n} (s i b D : Fin n) : Project.Formula 1 n := .existsE
  (.conj (pair.code (.bound s.succ) (.bound i.succ) .newest) (pair.code .newest (.bound b.succ) (.bound D.succ)))

theorem label_at {n} (v : Env V n) (s i b D : Fin n) : Project.Formula.satisfies v (label_m s i b D) ↔
    Label (M := M) (v.bound s) (v.bound i) (v.bound b) (v.bound D) := by
  simp only [Label,label_m,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    (KuratowskiZF.interpretation hM).realizes]
  rfl

private theorem label_exists (i b D : (V).Domain) : ∃ s, Label (M := M) s i b D := by
  obtain ⟨c,hc⟩ := (KuratowskiZF.interpretation hM).total b D
  obtain ⟨s,hs⟩ := (KuratowskiZF.interpretation hM).total i c
  exact ⟨s,c,hs,hc⟩

theorem label_unique {s i b D j B G} (l : Label (M := M) s i b D) (r : Label (M := M) s j B G) :
    i = j ∧ b = B ∧ D = G := by
  obtain ⟨_,l,lc⟩ := l
  obtain ⟨_,r,rc⟩ := r
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective l r
  exact ⟨rfl,(KuratowskiZF.interpretation hM).injective lc rc⟩

def Valid (w z F s : (V).Domain) := ∃ i b D, (V).mem i w ∧ Label (M := M) s i b D ∧ State (M := M) w z b D F
def Link (w z F s t : (V).Domain) := ∃ j b D i B G, Label (M := M) s j b D ∧ Label (M := M) t i B G ∧ Step hM w z F i b D B G
private def valid_m {n} (w z F s : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE
  (.conj (.mem (.bound 2) (.bound w.succ.succ.succ)) (.conj (label_m s.succ.succ.succ 2 1 0)
    (state_m w.succ.succ.succ z.succ.succ.succ 1 0 F.succ.succ.succ)))))
private abbrev up6 {n} (x : Fin n) := x.succ.succ.succ.succ.succ.succ
private def link_m {n} (w z F s t : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (label_m (up6 s) 5 4 3)
    (.conj (label_m (up6 t) 2 1 0) (step_m (up6 w) (up6 z) (up6 F) 2 4 3 1 0))))))))
private def tick_m {n} (i t : Fin n) : Project.Formula 1 n := .existsE (.existsE (label_m t.succ.succ i.succ.succ 1 0))

omit hM in
@[simp] private theorem valid_closed {n} (w z F s : Fin n) : (valid_m w z F s).FreeClosed := by
  simp -implicitDefEqProofs [valid_m,label_m,state_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]
omit hM in
@[simp] private theorem link_closed {n} (w z F s t : Fin n) : (link_m w z F s t).FreeClosed := by
  simp -implicitDefEqProofs [link_m,label_m,step_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]
omit hM in
@[simp] private theorem tick_closed {n} (i t : Fin n) : (tick_m i t).FreeClosed := by
  simp -implicitDefEqProofs [tick_m,label_m,Definitional.Formula.FreeClosed]

private theorem valid_at {n} (v : Env V n) (w z F s : Fin n) : Project.Formula.satisfies v (valid_m w z F s) ↔
    Valid (M := M) (v.bound w) (v.bound z) (v.bound F) (v.bound s) := by
  simp only [valid_m,Valid,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_mem_iff,label_at hM,state_at hM]
  rfl

private theorem link_at {n} (v : Env V n) (w z F s t : Fin n) : Project.Formula.satisfies v (link_m w z F s t) ↔
    Link hM (v.bound w) (v.bound z) (v.bound F) (v.bound s) (v.bound t) := by
  simp only [link_m,Link,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,label_at hM,step_at hM]
  rfl

private theorem tick_at {n} (v : Env V n) (i t : Fin n) : Project.Formula.satisfies v (tick_m i t) ↔
    ∃ B G, Label (M := M) (v.bound t) (v.bound i) B G := by
  simp only [tick_m,Project.Formula.satisfies_exists_iff,label_at hM]
  rfl

/-- An actual set of stages in the ambient model.  Its value at each
successor records the tick used to decide the request in the preceding scope. -/
theorem run {w z F b₀ D₀} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (qf : QuotedFalse (M := M) w F) (seed : State (M := M) w z b₀ D₀ F) :
    ∃ P H base, Label (M := M) base z b₀ D₀ ∧
      (∀ s, (V).mem s P ↔ Valid (M := M) w z F s) ∧ (V).IsSetFunctionFromTo I H w P ∧
      (∀ e, (∀ u, ¬ (V).mem u e) → (V).PairMember I e base H) ∧
      ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H → (V).PairMember I j t H →
        ∃ old b D B G, Label (M := M) s old b D ∧ Label (M := M) t i B G ∧ Step hM w z F i b D B G := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨e,he,hew⟩ := hw.1.1
  have eq := zf.1.eq_of_same_members z e (fun x => ⟨fun h => False.elim (ez x h),fun h => False.elim (he x h)⟩)
  subst e
  obtain ⟨square,sq⟩ := ZF.exists_cartesianProduct zf I w w
  obtain ⟨cube,cu⟩ := ZF.exists_cartesianProduct zf I w square
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push z).push F
  let φ : Project.UnarySchema 3 := ⟨valid_m 3 2 1 0,valid_closed ..⟩
  obtain ⟨P,cut⟩ := ZF.separation_exists_d zf φ env cube
  have car (s) : (V).mem s P ↔ Valid (M := M) w z F s := by
    have eqv := (cut s).trans (and_congr Iff.rfl (valid_at hM (env.push s) 3 2 1 0))
    refine ⟨fun hs => (eqv.mp hs).2,fun hs => eqv.mpr ⟨?_,hs⟩⟩
    obtain ⟨i,b,D,hi,⟨c,hc,hd⟩,st⟩ := hs
    have ⟨bn,dn⟩ := HenkinRebase.natural_fields hM st.1
    exact (cu s).mpr ⟨i,hi,c,(sq c).mpr ⟨b,bn,D,dn,hd⟩,hc⟩
  obtain ⟨idw,hid⟩ := Structure.Equinumerous.refl zf I w
  have self : (V).CardinalLessOrEqual I w w := ⟨idw,hid.1⟩
  have inf : (V).IsInfiniteCardinal I w w := ⟨ExistingCardinalBounds.omega_cardinal_l I zf hw,self⟩
  have squareSmall := ExistingCardinalBounds.infinite_product_l I zf hw inf self self sq
  obtain ⟨cubemap,hc⟩ := ExistingCardinalBounds.infinite_product_l I zf hw inf self squareSmall cu
  obtain ⟨incl,hi⟩ := ZF.exists_inclusionInjection zf I (show (V).MemberSubset P cube from fun s hs => ((cut s).mp hs).1)
  obtain ⟨J,inj⟩ := ZF.exists_compositionInjection zf I hi hc
  let link : Project.BinarySchema 3 := ⟨link_m 4 3 2 0 1,link_closed ..⟩
  obtain ⟨R,_,edges⟩ := ZF.exists_setRelationOn_of_denote zf I link env P
  have edge (s t) : (V).PairMember I t s R ↔ (V).mem t P ∧ (V).mem s P ∧ Link hM w z F s t :=
    (edges t s).trans (and_congr Iff.rfl (and_congr Iff.rfl (link_at hM ((env.push t).push s) 4 3 2 0 1)))
  obtain ⟨U,un⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) w P
  let tick : Project.BinarySchema 3 := ⟨tick_m 1 0,tick_closed ..⟩
  obtain ⟨Q,_,ticks⟩ := ZF.exists_setRelationOn_of_denote zf I tick env U
  have visit (i t) : (V).PairMember I i t Q ↔ (V).mem i U ∧ (V).mem t U ∧ ∃ B G, Label (M := M) t i B G :=
    (ticks i t).trans (and_congr Iff.rfl (and_congr Iff.rfl (tick_at hM ((env.push i).push t) 1 0)))
  obtain ⟨base,baseLabel⟩ := label_exists hM z b₀ D₀
  have start := (car base).mpr ⟨z,b₀,D₀,hew,baseLabel,seed⟩
  obtain ⟨H,fn,zero,next⟩ := GenericThrough.descending_sequence I zf hw inj start (R := R) (D := Q) (by
    intro i iw s hs
    obtain ⟨old,b,D,_,ls,st⟩ := (car s).mp hs
    obtain ⟨B,G,st',act⟩ := next_exists hM ow ez qf st i
    obtain ⟨t,lt⟩ := label_exists hM i B G
    have ht := (car t).mpr ⟨i,B,G,iw,lt,st'⟩
    exact ⟨t,ht,(edge s t).mpr ⟨ht,hs,old,b,D,i,B,G,ls,lt,act⟩,
      (visit i t).mpr ⟨(un i).mpr (Or.inl iw),(un t).mpr (Or.inr ht),B,G,lt⟩⟩)
  refine ⟨P,H,base,baseLabel,car,fn,zero,?_⟩
  intro i j s t succ is jt
  obtain ⟨_,rel,when⟩ := next i j s t succ is jt
  obtain ⟨old,b,D,k,B,G,ls,lt,act⟩ := ((edge s t).mp rel).2.2
  obtain ⟨B',G',lt'⟩ := ((visit i t).mp when).2.2
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lt lt'
  exact ⟨old,b,D,B,G,ls,lt,act⟩

private def seed_m {m} (w z : Fin m) : Source.Formula m :=
  let u := HornBinderSyntax.old 2 w
  let e := HornBinderSyntax.old 2 z
  let D := HornBinderSyntax.slot 2 0
  let F := HornBinderSyntax.slot 2 1
  HornBinderSyntax.existsMany 2 ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) u F).conj
    ((FormulaCodeSyntax.formulaCode u D e e).conj (HenkinConditions.consistent u e e D F)))

omit hM in
private theorem seed_source : Source.Derives (Source.SetLanguage.ZF.at 0)
    (((InternalConsistency.con (m := 2) false).imp ((OmegaSyntax.omega 0).imp ((OmegaSyntax.empty 1).imp (seed_m 0 1)))).close) := by
  open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax HornBinderSyntax in
    apply close_derives
    repeat apply Derives.impI
    let Γ := Context.add (empty (1 : Fin 2)) (Context.add (omega 0) (Context.add (InternalConsistency.con false) (SetLanguage.ZF.at 2)))
    have zf : ZFContext.Evidence Γ := ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF _) _) _) _
    have ow : Derives Γ (omega 0) := .hyp (Or.inr (Or.inl rfl))
    have ez : Derives Γ (empty 1) := .hyp (Or.inl rfl)
    have initial := HenkinConditions.start zf 0 1 ow ez (.hyp (Or.inr (Or.inr (Or.inl rfl))))
    refine NativeProofQuotation.eliminate_objects zf 2 (fun r v =>
      (PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) (r 0) (v 0)).conj
        ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) (r 0) (v 1)).conj
          (HenkinConditions.consistent (r 0) (r 1) (r 1) (v 0) (v 1)))) initial _ ?_
    intro n Δ r v zf₁ move row
    have zero := of_eq (empty_rename _ r) (move ez)
    have dt := PureQuotationFormulaTyping.formula_type zf₁ (.truth : PureSyntaxQuotation.Fm [] []) (r 0) (r 1) (r 1) (v 0)
      (of_eq (omega_rename _ r) (move ow)) zero zero (.conjL row)
    simp only [seed_m,existsMany_rename,Source.Formula.rename,PureQuotationSyntax.formula_rename,FormulaCodeSyntax.formulaCode_rename,
      HenkinConditions.consistent_rename,lift_old,lift_slot]
    apply HornBinderRules.intro_many 2 _ v
    simp only [Source.Formula.rename,PureQuotationSyntax.formula_rename,FormulaCodeSyntax.formulaCode_rename,
      HenkinConditions.consistent_rename,assign_old,assign_slot]
    exact .conjI (.conjL (.conjR row)) (.conjI dt (.conjR (.conjR row)))

theorem seeded (env : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem env (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (env 0)) (ez : ∀ t, ¬ (V).mem t (env 1)) :
    ∃ D F, QuotedFalse (M := M) (env 0) F ∧ State (M := M) (env 0) (env 1) (env 1) D F := by
  have cert := HenkinRebase.source_at hM _ seed_source env
  have init : Source.Formula.Realize (V).mem env (seed_m 0 1) :=
    cert con ((ConstructibleParameters.omega_at _ env 0).mpr ow) ez
  have s0 : HornBinderSyntax.slot (m := 2) 2 0 = (Fin.last 2).castSucc := rfl
  have s1 : HornBinderSyntax.slot (m := 2) 2 1 = Fin.last 3 := rfl
  simp -implicitDefEqProofs only [seed_m,HornBinderSyntax.existsMany,Source.Formula.Realize,quote_at,
    HenkinRebase.typed_at,cons_at,HornBinderSyntax.old,s0,s1,Fin.lastCases_last,Fin.lastCases_castSucc] at init
  exact init

private abbrev up5 {n} (x : Fin n) := x.succ.succ.succ.succ.succ
private abbrev up4 {n} (x : Fin n) := x.succ.succ.succ.succ

private def boundary_m {n} (w z F i s t : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE (.existsE (.existsE
  (.conj (label_m (up5 s) 4 3 2) (.conj (label_m (up5 t) (up5 i) 1 0)
    (step_m (up5 w) (up5 z) (up5 F) (up5 i) 3 2 1 0)))))))

def path_m {n} (w z D F P H base : Fin n) : Project.Formula 1 n :=
  .conj (label_m base z z D)
    (.conj (.forallE (.iff (.mem .newest (.bound P.succ)) (valid_m w.succ z.succ F.succ 0)))
      (.conj (Project.Formula.isFunctionFromTo pair (.bound H) (.bound w) (.bound P))
        (.conj (.forallE (.imp (Project.Formula.isEmpty .newest)
          (Project.Formula.orderedPairMem pair .newest (.bound base.succ) (.bound H.succ))))
          (.forallE (.forallE (.forallE (.forallE (.imp (Project.Formula.isSuccessor (.bound 2) (.bound 3))
            (.imp (Project.Formula.orderedPairMem pair (.bound 3) (.bound 1) (.bound (up4 H)))
              (.imp (Project.Formula.orderedPairMem pair (.bound 2) .newest (.bound (up4 H)))
                (boundary_m (up4 w) (up4 z) (up4 F) 3 1 0)))))))))))

/-- From the original internal Con(ZF), one internal omega carries all
accepted steps. The very same H supplies both endpoints of every step. -/
def sentence : Project.Sentence where
  formula := Project.Formula.forallClosure 2 (.imp (ProjectSyntax.encode id (InternalConsistency.con (m := 2) false))
    (.imp (ProjectSyntax.encode id (OmegaSyntax.omega 0)) (.imp (Project.Formula.isEmpty (.bound 1))
      (.existsE (.existsE (.existsE (.existsE (.existsE
        (.conj (ProjectSyntax.encode id (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 5 3))
          (.conj (state_m 5 6 6 4 3) (path_m 5 6 4 3 2 1 0)))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,path_m,boundary_m,label_m,step_m,state_m,
      ProjectSyntax.freeClosed,Project.Formula.isFunctionFromTo,Project.Formula.isSuccessor,Project.Formula.isEmpty]

omit hM in
theorem kernel_certificate : FirstOrder.Derives nativeZF [] (Project.fo_sentence sentence) := by
  apply ModelTransfer.derives
  intro N hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) sentence]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro v
  simp -implicitDefEqProofs only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
    path_m,boundary_m,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation hN) (ModelTransfer.extensionality hN),
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_isSuccessor_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hN),label_at hN,valid_at hN,step_at hN,
    state_at hN,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN),ConstructibleParameters.omega_at,quote_at]
  intro con ow ez
  obtain ⟨D,F,qf,st⟩ := seeded hN v con ow ez
  obtain ⟨P,H,base,start,car,fn,zero,step⟩ := run hN ow ez qf st
  exact ⟨D,F,P,H,base,qf,st,start,car,fn,zero,step⟩

theorem step_scope {w z F tick b D B G} (a : Step hM w z F tick b D B G) :
    b = B ∨ (V).SuccessorOf B b := by
  rcases a with ⟨_,rfl,_⟩ | ⟨A,_,r⟩
  · exact Or.inl rfl
  · let v : Fin 8 → (V).Domain := w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: Fin.elim0
    have raw := (record_at v 0 1 2 3 4 5 6 7).mpr r
    unfold HenkinStep.record at raw
    have order : Source.Formula.Realize (V).mem v ((Source.Formula.equal 2 6).disj (OmegaSyntax.successor 6 2)) :=
      raw.2.2.1
    rcases order with e | s
    · exact Or.inl e
    · have eq (x y : (V).Domain) : x = y ↔ (V).SameMembers x y :=
        ⟨fun e => e ▸ fun _ => Iff.rfl,(ModelTransfer.extensionality hM).eq_of_same_members x y⟩
      have succ : (V).SuccessorOf B b := by
        simp only [OmegaSyntax.successor,InsertSyntax.insert,Source.Formula.iff,Source.Formula.Realize,
          Fin.lastCases_last,Fin.lastCases_castSucc,eq] at s
        exact fun x => ⟨(s x).1,(s x).2⟩
      exact Or.inr succ

private theorem step_grows {w z F tick b D B G} (a : Step hM w z F tick b D B G) :
    b = B ∨ (V).mem b B :=
  (step_scope hM a).imp_right (fun succ => (succ b).mpr (Or.inr (fun _ => Iff.rfl)))

def Adjacent (w z F H : (V).Domain) := ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H →
  (V).PairMember I j t H → ∃ old b D B G, Label (M := M) s old b D ∧ Label (M := M) t i B G ∧ Step hM w z F i b D B G

omit hM in
@[simp] theorem path_closed {n} (w z D F P H base : Fin n) : (path_m w z D F P H base).FreeClosed := by
  simp -implicitDefEqProofs [path_m,boundary_m,label_m,step_m,ProjectSyntax.freeClosed,Definitional.Formula.FreeClosed,Project.Formula.isFunctionFromTo,
    Project.Formula.isSuccessor,Project.Formula.isEmpty]

theorem path_at {n} (v : Env V n) (w z D F P H base : Fin n) :
    Project.Formula.satisfies v (path_m w z D F P H base) ↔
    Label (M := M) (v.bound base) (v.bound z) (v.bound z) (v.bound D) ∧
    (∀ s, (V).mem s (v.bound P) ↔ Valid (M := M) (v.bound w) (v.bound z) (v.bound F) s) ∧
    (V).IsSetFunctionFromTo I (v.bound H) (v.bound w) (v.bound P) ∧
    (∀ e, (∀ u, ¬ (V).mem u e) → (V).PairMember I e (v.bound base) (v.bound H)) ∧
    Adjacent hM (v.bound w) (v.bound z) (v.bound F) (v.bound H) := by
  simp -implicitDefEqProofs only [path_m,boundary_m,Adjacent,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_isSuccessor_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    label_at hM,valid_at hM,step_at hM]
  rfl

private def LabeledLE (s t : (V).Domain) := ∃ j b D i B G, Label (M := M) s j b D ∧
  Label (M := M) t i B G ∧ (b = B ∨ (V).mem b B)

private def le_m {n} (s t : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (label_m (up6 s) 5 4 3)
    (.conj (label_m (up6 t) 2 1 0) (.disj (Project.Formula.extensionalEq (.bound 4) (.bound 1)) (.mem (.bound 4) (.bound 1))))))))))

private theorem le_at {n} (v : Env V n) (s t : Fin n) : Project.Formula.satisfies v (le_m s t) ↔
    LabeledLE (M := M) (v.bound s) (v.bound t) := by
  simp only [le_m,LabeledLE,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),label_at hM]
  rfl

theorem persistent_scope {w z F P H} (hw : (V).IsOmega w)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (adj : Adjacent hM w z F H) {i j x y old b D now B G}
    (lt : (V).mem i j) (ix : (V).PairMember I i x H) (jy : (V).PairMember I j y H)
    (lx : Label (M := M) x old b D) (ly : Label (M := M) y now B G) : b = B ∨ (V).mem b B := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 1 := ⟨fun _ => w,fun _ => w⟩
  let ψ : Project.BinarySchema 1 := ⟨le_m 1 0,by simp -implicitDefEqProofs [le_m,label_m,Definitional.Formula.FreeClosed]⟩
  have read (x y) : ψ.denote env x y ↔ LabeledLE (M := M) x y := le_at hM ((env.push x).push y) 1 0
  have path := ZF.rel_chain_l I zf ψ env hw fn (by
    intro s t u _ _ hu st tu
    obtain ⟨l,a,A,k,c,C,ls,mt,hac⟩ := (read s t).mp st
    obtain ⟨k',c',C',m,d,E,mt',lu,hcd⟩ := (read t u).mp tu
    obtain ⟨rfl,rfl,rfl⟩ := label_unique hM mt mt'
    obtain ⟨k'',d',E',_,lu',state⟩ := (car u).mp hu
    obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lu lu'
    apply (read s u).mpr
    refine ⟨l,a,A,m,d,E,ls,lu,?_⟩
    rcases hac with rfl | ac
    · exact hcd
    rcases hcd with rfl | cd
    · exact Or.inr ac
    · exact Or.inr ((hw.members_areOrdinals zf d (HenkinRebase.natural_fields hM state.1).1).transitive c cd a ac)) (by
    intro r t x y su rx ty
    obtain ⟨old,a,A,c,C,lx,ly,act⟩ := adj r t x y su rx ty
    exact (read x y).mpr ⟨old,a,A,r,c,C,lx,ly,step_grows hM act⟩)
  obtain ⟨_,_,_,_,_,_,lx',ly',ab⟩ := (read x y).mp (path i j x y lt ix jy)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lx lx'
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ly ly'
  exact ab

private def PairNumber (w a b n : (V).Domain) := Source.Formula.Realize (V).mem (w ::: a ::: b ::: n ::: Fin.elim0)
  (SyntaxLogicalSyntax.binaryCode 0 0 1 2 3)

omit hM in
private theorem pair_at {n} (v : Fin n → (V).Domain) (w a b p : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.binaryCode 0 w a b p) ↔ PairNumber (M := M) (v w) (v a) (v b) (v p) := by
  have eq := SyntaxLogicalSyntax.binaryCode_rename 0 (0 : Fin 4) 1 2 3 (w ::: a ::: b ::: p ::: Fin.elim0)
  change _ = SyntaxLogicalSyntax.binaryCode 0 w a b p at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [PairNumber,map_cons,map_nil]

private theorem pair_fields {w a b c d n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (h : PairNumber (M := M) w a b n) (h' : PairNumber (M := M) w c d n) : a = c ∧ b = d := by
  let law : Source.Formula 6 := (OmegaSyntax.omega 0).imp ((SyntaxLogicalSyntax.binaryCode 0 0 1 2 5).imp
    ((SyntaxLogicalSyntax.binaryCode 0 0 3 4 5).imp ((Source.Formula.equal 1 3).conj (.equal 2 4))))
  have cert : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
    apply SourceAlgebra.close_derives
    repeat apply Source.Derives.impI
    apply SyntaxLogicalFields.binary_fields (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 0 1 2 3 4 5
    all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr
  let v : Fin 6 → (V).Domain := w ::: a ::: b ::: c ::: d ::: n ::: Fin.elim0
  have row := HenkinRebase.source_at hM law cert v
  simp -implicitDefEqProofs only [law,Source.Formula.Realize,ConstructibleParameters.omega_at,pair_at] at row
  exact row ow h h'

omit hM in
private theorem event_pairs {w pad b p k i} (ev : Event (M := M) w pad b p k i) :
    PairNumber (M := M) w b p k ∧ PairNumber (M := M) w pad k i := by
  let v : Fin 6 → (V).Domain := w ::: pad ::: b ::: p ::: k ::: i ::: Fin.elim0
  have row := (event_at v 0 1 2 3 4 5).mpr ev
  exact ⟨(pair_at v 0 2 3 4).mp row.1,(pair_at v 0 1 4 5).mp row.2⟩

private theorem event_fields {w pad b p k i pad' b' p' k'} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (e : Event (M := M) w pad b p k i) (e' : Event (M := M) w pad' b' p' k' i) : b = b' ∧ p = p' := by
  have ⟨a,t⟩ := event_pairs e
  have ⟨c,u⟩ := event_pairs e'
  obtain ⟨_,rfl⟩ := pair_fields hM ow t u
  exact pair_fields hM ow a c

private theorem schedule {w pad b p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hn : (V).mem pad w) (hb : (V).mem b w) (hp : (V).mem p w) :
    ∃ k i, Event (M := M) w pad b p k i ∧ (V).mem i w ∧ (V).mem pad i := by
  let v : Fin 4 → (V).Domain := w ::: pad ::: b ::: p ::: Fin.elim0
  let law : Source.Formula 4 := (OmegaSyntax.omega 0).imp ((Source.Formula.mem 1 0).imp
    ((Source.Formula.mem 2 0).imp ((Source.Formula.mem 3 0).imp (HenkinSchedule.visit 0 1 2 3))))
  have cert := (GodelDefOutput.close_semantics (V).mem law).mp ((Translation.realizes_sentence M _).mp
    (HenkinSchedule.kernel_certificate.semantically_entails M hM)) v
  have s0 : HornBinderSyntax.slot (m := 4) 2 0 = (Fin.last 4).castSucc := rfl
  have s1 : HornBinderSyntax.slot (m := 4) 2 1 = Fin.last 5 := rfl
  simp -implicitDefEqProofs only [law,Source.Formula.Realize,ConstructibleParameters.omega_at,
    HenkinSchedule.visit,HornBinderSyntax.existsMany,event_at,HornBinderSyntax.old,s0,s1,Fin.lastCases_last,Fin.lastCases_castSucc] at cert
  exact cert ow hn hb hp

/-- Every well-formed request from any earlier stage is actually decided
after every later internal deadline, on this same set-coded run. -/
theorem meets {w z F P H j before old b D p pad} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (adj : Adjacent hM w z F H) (jb : (V).PairMember I j before H) (lb : Label (M := M) before old b D)
    (ty : HenkinRebase.Typed (M := M) w z b p) (bound : (V).mem pad w) (later : j = pad ∨ (V).mem j pad) :
    ∃ i k s t old' c C B G A, (V).mem pad i ∧ (V).SuccessorOf k i ∧ (V).PairMember I i s H ∧ (V).PairMember I k t H ∧
      Label (M := M) s old' c C ∧ Label (M := M) t i B G ∧ HenkinRebase.Rebased hM w z b p c A ∧ Record (M := M) w z c C A F B G := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have ⟨hb,hp⟩ := HenkinRebase.natural_fields hM ty
  obtain ⟨key,i,ev,iw,li⟩ := schedule hM ow bound hb hp
  obtain ⟨s,hs,is⟩ := fn.2.2 i iw
  obtain ⟨k,succ,kw⟩ := hw.1.2 i iw
  obtain ⟨t,_,kt⟩ := fn.2.2 k kw
  obtain ⟨old',c,C,B,G,ls,lt,step⟩ := adj i k s t succ is kt
  have ji := later.elim (fun eq => eq.symm ▸ li) (fun jl => (hw.members_areOrdinals zf i iw).transitive pad li j jl)
  have bc := persistent_scope hM hw car fn adj ji jb is lb ls
  obtain ⟨_,_,_,_,ls',st⟩ := (car s).mp hs
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  obtain ⟨A,reb⟩ := HenkinRebase.rebase_exists hM ow ty (HenkinRebase.natural_fields hM st.1).1 bc
  rcases step with ⟨idle,_,_⟩ | ⟨A',⟨pad',b',p',key',ev',reb'⟩,act⟩
  · exact False.elim (idle ⟨A,pad,b,p,key,ev,reb⟩)
  · obtain ⟨rfl,rfl⟩ := event_fields hM ow ev ev'
    exact ⟨i,k,s,t,old',c,C,B,G,A',li,succ,is,kt,ls,lt,reb',act⟩

private abbrev up10 {n} (x : Fin n) := up5 (up5 x)
private abbrev up7 {n} (x : Fin n) := (up6 x).succ

private def met_m {n} (w z F H b p pad : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
    (.conj (.mem (.bound (up10 pad)) (.bound 9)) (.conj (Project.Formula.isSuccessor (.bound 8) (.bound 9))
      (.conj (Project.Formula.orderedPairMem pair (.bound 9) (.bound 7) (.bound (up10 H)))
        (.conj (Project.Formula.orderedPairMem pair (.bound 8) (.bound 6) (.bound (up10 H)))
          (.conj (label_m 7 5 4 3) (.conj (label_m 6 9 2 1)
            (.conj (HenkinRebase.rebase_m (up10 w) (up10 z) (up10 b) (up10 p) 4 0)
              (ProjectSyntax.encode id (HenkinStep.record (up10 w) (up10 z) 4 3 0 (up10 F) 2 1))))))))))))))))))

def fair_m {n} (w z F H : Fin n) : Project.Formula 1 n :=
  .forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE
    (.imp (Project.Formula.orderedPairMem pair (.bound 6) (.bound 5) (.bound (up7 H)))
      (.imp (label_m 5 4 3 2) (.imp (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode (up7 w) 1 (up7 z) 3))
        (.imp (.mem .newest (.bound (up7 w))) (.imp (.disj (Project.Formula.extensionalEq (.bound 6) .newest) (.mem (.bound 6) .newest))
          (met_m (up7 w) (up7 z) (up7 F) (up7 H) 3 1 0))))))))))))

omit hM in
@[simp] theorem fair_closed {n} (w z F H : Fin n) : (fair_m w z F H).FreeClosed := by
  simp -implicitDefEqProofs [fair_m,met_m,label_m,ProjectSyntax.freeClosed,Definitional.Formula.FreeClosed,Project.Formula.isSuccessor]

theorem fair_at {n} (v : Env V n) (w z F H : Fin n) {P : (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v.bound w))
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) (v.bound w) (v.bound z) (v.bound F) s)
    (fn : (V).IsSetFunctionFromTo I (v.bound H) (v.bound w) P)
    (adj : Adjacent hM (v.bound w) (v.bound z) (v.bound F) (v.bound H)) :
    Project.Formula.satisfies v (fair_m w z F H) := by
  simp -implicitDefEqProofs only [fair_m,met_m,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isSuccessor_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    label_at hM,HenkinRebase.rebase_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    HenkinRebase.typed_at,record_at]
  intro j s old b D p pad js hs ty bound later
  exact meets hM ow car fn adj js hs ty bound later

/-- This closed kernel judgment binds the entire Henkin run, including
the cofinal decisions at every scope introduced by that same run. -/
def fairSentence : Project.Sentence where
  formula := Project.Formula.forallClosure 2 (.imp (ProjectSyntax.encode id (InternalConsistency.con (m := 2) false))
    (.imp (ProjectSyntax.encode id (OmegaSyntax.omega 0)) (.imp (Project.Formula.isEmpty (.bound 1))
      (.existsE (.existsE (.existsE (.existsE (.existsE
        (.conj (ProjectSyntax.encode id (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 5 3))
          (.conj (state_m 5 6 6 4 3) (.conj (path_m 5 6 4 3 2 1 0) (fair_m 5 6 3 1))))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,path_m,boundary_m,label_m,step_m,state_m,met_m,fair_m,
      ProjectSyntax.freeClosed,Project.Formula.isFunctionFromTo,Project.Formula.isSuccessor,Project.Formula.isEmpty]

omit hM in
theorem fair_kernel : FirstOrder.Derives nativeZF [] (Project.fo_sentence fairSentence) := by
  apply ModelTransfer.derives
  intro N hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) fairSentence]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro v
  simp -implicitDefEqProofs only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
    path_m,boundary_m,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation hN) (ModelTransfer.extensionality hN),
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_isSuccessor_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hN),label_at hN,valid_at hN,step_at hN,
    state_at hN,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN),ConstructibleParameters.omega_at,quote_at]
  intro con ow ez
  obtain ⟨D,F,qf,st⟩ := seeded hN v con ow ez
  obtain ⟨P,H,base,start,car,fn,zero,step⟩ := run hN ow ez qf st
  let env : Env (Project.FirstOrderSemantics.reduct N) 7 := (((((⟨v,free⟩ : Env _ 2).push D).push F).push P).push H).push base
  exact ⟨D,F,P,H,base,qf,st,⟨start,car,fn,zero,step⟩,fair_at hN env 5 6 3 1 ow car fn step⟩

private abbrev test := OriginalAxiomCodeTest.test false

def Consequence (w z b D X : (V).Domain) := Source.Formula.Realize (V).mem (w ::: z ::: b ::: D ::: X ::: Fin.elim0)
  (InternalProofBackground.implication test 0 1 2 3 4)

omit hM in
theorem consequence_at {n} (v : Fin n → (V).Domain) (w z b D X : Fin n) :
    Source.Formula.Realize (V).mem v (InternalProofBackground.implication test w z b D X) ↔
      Consequence (M := M) (v w) (v z) (v b) (v D) (v X) := by
  have eq := InternalProofBackground.implication_rename test (0 : Fin 5) 1 2 3 4 (w ::: z ::: b ::: D ::: X ::: Fin.elim0)
  change _ = InternalProofBackground.implication test w z b D X at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [Consequence,map_cons,map_nil]

private def carryLaw : Source.Formula 9 := (OmegaSyntax.omega 0).imp ((OmegaSyntax.empty 1).imp
  ((FormulaCodeSyntax.formulaCode 0 3 1 2).imp ((FormulaCodeSyntax.formulaCode 0 8 1 2).imp
    ((HenkinStep.record 0 1 2 3 4 5 6 7).imp ((InternalProofBackground.implication test 0 1 2 3 8).imp
      (HenkinConsequence.carry 0 1 2 8 6 7))))))

private theorem carry_law_at (v : Fin 9 → (V).Domain) : Source.Formula.Realize (V).mem v carryLaw :=
  (GodelDefOutput.close_semantics (V).mem carryLaw).mp ((Translation.realizes_sentence M _).mp
    (HenkinConsequence.kernel_certificate.semantically_entails M hM)) v

omit hM in
theorem read_carry {n} (v : Fin n → (V).Domain) (w z b X B G : Fin n)
    (h : Source.Formula.Realize (V).mem v (HenkinConsequence.carry w z b X B G)) :
    ∃ Y, ((v b = v B ∧ v X = Y) ∨ HenkinRebase.Shift (M := M) (v w) (v z) (v b) (v X) (v B) Y) ∧
      Consequence (M := M) (v w) (v z) (v B) (v G) Y := by
  simp -implicitDefEqProofs only [HenkinConsequence.carry,HenkinConsequence.lifted,Source.Formula.Realize,
    HenkinRebase.shift_at,consequence_at,Fin.lastCases_castSucc,Fin.lastCases_last] at h
  exact h

private theorem transport {w z orig p b D B G F A X} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (dt : HenkinRebase.Typed (M := M) w z b D)
    (old : HenkinRebase.Rebased hM w z orig p b X) (dx : Consequence (M := M) w z b D X)
    (r : Record (M := M) w z b D A F B G) : ∃ Y, HenkinRebase.Rebased hM w z orig p B Y ∧ Consequence (M := M) w z B G Y := by
  let v : Fin 9 → (V).Domain := w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: X ::: Fin.elim0
  have h := carry_law_at hM v
  unfold carryLaw at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have e : Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) := by
    simp only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc]
    exact ez
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ e
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 2 3).mpr dt)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((HenkinRebase.typed_at v 0 1 2 8).mpr (HenkinRebase.rebased_typed hM old))
  have h₅ := HenkinRebase.apply_imp (M := M) h₄ ((record_at v 0 1 2 3 4 5 6 7).mpr r)
  have out := HenkinRebase.apply_imp (M := M) h₅ ((consequence_at v 0 1 2 3 8).mpr dx)
  obtain ⟨Y,hy,gy⟩ := read_carry v 0 1 2 8 6 7 out
  change (b = B ∧ X = Y) ∨ HenkinRebase.Shift (M := M) w z b X B Y at hy
  refine ⟨Y,?_,gy⟩
  rcases hy with ⟨rfl,rfl⟩ | raised
  · exact old
  · obtain ⟨u,ru,wu⟩ := HenkinRebase.rebase_next hM ow old (HenkinRebase.shift_succ hM ow raised)
    obtain rfl := HenkinRebase.shift_unique hM ow raised wu
    exact ru

def Accepted (w z orig p s : (V).Domain) := ∃ old b D X, Label (M := M) s old b D ∧
  HenkinRebase.Rebased hM w z orig p b X ∧ Consequence (M := M) w z b D X

def accepted_m {n} (w z orig p s : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE (.existsE
  (.conj (label_m (up4 s) 3 2 1) (.conj (HenkinRebase.rebase_m (up4 w) (up4 z) (up4 orig) (up4 p) 2 0)
    (ProjectSyntax.encode id (InternalProofBackground.implication test (up4 w) (up4 z) 2 1 0)))))))

theorem accepted_at {n} (v : Env V n) (w z orig p s : Fin n) : Project.Formula.satisfies v (accepted_m w z orig p s) ↔
    Accepted hM (v.bound w) (v.bound z) (v.bound orig) (v.bound p) (v.bound s) := by
  simp only [Accepted,accepted_m,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,label_at hM,
    HenkinRebase.rebase_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),consequence_at]
  rfl

omit hM in
@[simp] theorem accepted_closed {n} (w z orig p s : Fin n) : (accepted_m w z orig p s).FreeClosed := by
  simp -implicitDefEqProofs [accepted_m,label_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

/-- A consequence survives every later internal stage, transporting its
free parameters along the same weakening relation used by the schedule. -/
theorem persistent {w z F P H orig p i j s t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H)
    (ij : (V).mem i j) (is : (V).PairMember I i s H) (jt : (V).PairMember I j t H)
    (initial : Accepted hM w z orig p s) : Accepted hM w z orig p t := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 4 := (((⟨fun _ => w,fun _ => w⟩ : Env V 1).push z).push orig).push p
  let φ : Project.BinarySchema 4 := ⟨.imp (accepted_m 5 4 3 2 1) (accepted_m 5 4 3 2 0),by
    simp -implicitDefEqProofs [accepted_m,label_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  have read (s t) : φ.denote env s t ↔ (Accepted hM w z orig p s → Accepted hM w z orig p t) := by
    simp only [φ,Project.BinarySchema.denote,Project.Formula.satisfies_imp_iff,accepted_at hM]
    rfl
  have chain := ZF.rel_chain_l I zf φ env hw fn (by
    intro x y u _ _ _ xy yu
    exact (read x u).mpr (fun h => (read y u).mp yu ((read x y).mp xy h))) (by
    intro i j x y succ ix jy
    obtain ⟨tick,b,D,B,G,lx,ly,step⟩ := adj i j x y succ ix jy
    apply (read x y).mpr
    rintro ⟨_,_,_,X,lx',rx,dx⟩
    obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lx lx'
    rcases step with ⟨_,eqB,eqG⟩ | ⟨A,_,r⟩
    · subst B
      subst G
      exact ⟨i,b,D,X,ly,rx,dx⟩
    · obtain ⟨_,_,_,_,lx'',st⟩ := (car x).mp (fn.output_mem_of_pairMember ix)
      obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lx lx''
      obtain ⟨Y,ry,gy⟩ := transport hM ow ez st.1 rx dx r
      exact ⟨i,B,G,Y,ly,ry,gy⟩)
  exact (read s t).mp (chain i j s t ij is jt) initial

end PPAC.Migration.HenkinTrajectory
