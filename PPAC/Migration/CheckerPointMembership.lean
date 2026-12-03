import PPAC.Migration.CheckerPointOpening
import PPAC.Migration.HenkinBoundFields

namespace PPAC.Migration.CheckerPointMembership
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinFormulaShape HenkinOpeningFrame CheckerPointOpening
open HornBinderSyntax (old slot existsMany)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private def operands {m} (w z i n : Fin m) (x : Fin 3 → Fin m) : Source.Formula m :=
  (SyntaxAtomSyntax.zeroScalar w (x 0)).conj ((SyntaxVariableSyntax.code true w z (x 1)).conj
    ((SyntaxVariableSyntax.code true w i (x 2)).conj (SyntaxAtomSyntax.memberCode w (x 0) (x 1) (x 2) n)))

private theorem operands_rename {m l} (w z i n : Fin m) (x : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (operands w z i n x).rename r = operands (r w) (r z) (r i) (r n) (r ∘ x) := by
  simp only [operands,Source.Formula.rename,SyntaxAtomSyntax.zeroScalar_rename,
    SyntaxVariableSyntax.code_rename,SyntaxAtomSyntax.memberCode_rename,Function.comp_apply]

include hM in
theorem source_operands (k : Nat) {w z i xs n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (idx : Num (M := M) k i) (nat : ∀ j, (V).mem (xs j) w)
    (val : Value (M := M) (ForcingCollectionPoint.boundMember k) w xs n) :
    ∃ x y, VariableCode (M := M) true w z x ∧ VariableCode (M := M) true w i y ∧ HenkinRelations.Atom (M := M) true w x y n := by
  let v : Fin 7 → (V).Domain := w ::: z ::: i ::: n ::: xs
  let f : Fin 3 → Fin 7 := fun j => j.succ.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem v
  let out : Source.Formula 7 := existsMany 3 (operands (old 3 0) (old 3 1) (old 3 2) (old 3 3) (slot 3))
  have hg : Source.Derives Γ (HornExprSyntax.graph (ForcingCollectionPoint.boundMember k) 0 f 3) :=
    .hyp ((value_at v _ 0 f 3).mpr val)
  have proof : Source.Derives Γ out := by
    apply ForcingCollectionPoint.with_member_head (SourceInterpretation.zf hM v) k f 0 1 2 3
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((num_at v k 2).mpr idx))
      (.conjI (.hyp (nat 0)) (.conjI (.hyp (nat 1)) (.conjI (.hyp (nat 2)) HornRuleSyntax.truth_proved))) hg
    intro l Δ r u _ _ hs hx hy hd
    simp only [out,HornBinderSyntax.existsMany_rename,operands_rename]
    apply HornBinderRules.intro_many 3 _ u
    rw [operands_rename]
    simpa only [Function.comp_def,HornBinderSyntax.assign_old,HornBinderSyntax.assign_slot,
      HornBinderSyntax.lift_old,HornBinderSyntax.lift_slot] using
      (show Source.Derives Δ (operands (r 0) (r 1) (r 2) (r 3) u) from .conjI hs (.conjI hx (.conjI hy hd)))
  obtain ⟨e,keep,hs,hx,hy,hd⟩ := CheckerAtomReading.unpack 3 (SourceInterpretation.read v proof)
  have sx := (symbol_at e (old 3 0) (slot 3 0)).mp hs
  have tx := (variable_at e true (old 3 0) (old 3 1) (slot 3 1)).mp hx
  have ty := (variable_at e true (old 3 0) (old 3 2) (slot 3 2)).mp hy
  have tm := (member_at e (old 3 0) (slot 3 0) (slot 3 1) (slot 3 2) (old 3 3)).mp hd
  simp only [keep] at sx tx ty tm
  exact ⟨_,_,tx,ty,_,sx,tm⟩

def Membership (w a b : (V).Domain) (l r : Slot (V).Domain) (p : (V).Domain) :=
  ∃ x y, Reads (M := M) w a b l x ∧ Reads (M := M) w a b r y ∧
    HenkinRelations.Atom (M := M) true w x y p ∧ HenkinRebase.Typed (M := M) w a b p

include hM in
/-- Reading the two protected slots after the parameter substitution gives an
actual membership instruction. No test on the raw formula's number is used. -/
theorem after_parameters (k : Nat) {w z i xs n R S a b c d q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (idx : Num (M := M) k i) (nat : ∀ j, (V).mem (xs j) w)
    (val : Value (M := M) (ForcingCollectionPoint.boundMember k) w xs n)
    (fz : HenkinBoundFields.Fixed (M := M) w R a 0) (fi : HenkinBoundFields.Fixed (M := M) w R a k)
    (mix : Mixed (M := M) w R S a b c d n q) : Membership (M := M) w c d (.inl 0) (.inl k) q := by
  obtain ⟨x,y,hx,hy,hd⟩ := source_operands hM k ow ez idx nat val
  obtain ⟨X,Y,hq,mx,my⟩ := HenkinMixedHeads.atom hM ow hd mix
  exact ⟨X,Y,HenkinBoundFields.read_fixed hM ow fz ez hx mx,
    HenkinBoundFields.read_fixed hM ow fi idx hy my,hq,HenkinMixedHeads.typed mix⟩

inductive Action (D : Type) where
  | parameters (depth : Nat) (scope : D)
  | rebase (depth : Nat) (source target : D)
  | openName (depth : Nat) (name scope : D)

include hM in
/-- Read a membership atom against an actual substitution column. The two
indices are recovered from the source code, so the column may have any
internal length. -/
theorem at_column (k : Nat) {w z i xs n R S a b q l r} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (idx : Num (M := M) k i) (nat : ∀ j, (V).mem (xs j) w)
    (val : Value (M := M) (ForcingCollectionPoint.boundMember k) w xs n)
    (mix : Mixed (M := M) w R S a z z b n q) (lw : (V).mem l w) (rw' : (V).mem r w)
    (left : (V).mem z a → ∃ t, Field (M := M) w R z t ∧ NameTerm (M := M) w l b t)
    (right : (V).mem i a → ∃ t, Field (M := M) w R i t ∧ NameTerm (M := M) w r b t) :
    Membership (M := M) w z b (.inr l) (.inr r) q := by
  obtain ⟨x,y,vx,vy,head⟩ := source_operands hM k ow ez idx nat val
  obtain ⟨X,Y,hq,mx,my⟩ := HenkinMixedHeads.atom hM ow head mix
  have read {j t u c} {index : Nat} (num : Num (M := M) index j) (code : VariableCode (M := M) true w j t)
      (image : MixedTerm (M := M) w R S a z z b t u)
      (cw : (V).mem c w) (get : (V).mem j a → ∃ v, Field (M := M) w R j v ∧ NameTerm (M := M) w c b v) :
      Reads (M := M) w z b (.inr c) u := by
    let v := w ::: R ::: S ::: a ::: z ::: b ::: t ::: u ::: j ::: Fin.elim0
    let Γ := SourceInterpretation.valuation (V).mem v
    have pr : Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted 0 1 2 3 4 4 5 6 7) :=
      .hyp ((mixedTerm_at v 0 1 2 3 4 4 5 6 7).mpr image)
    have om : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
    have lists := Source.Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ pr)
    have fields := SyntaxCodedMixedTermFields.at_field (SourceInterpretation.zf hM v) true 0 1 2 3 4 4 5 6 7 8
      om lists (.hyp ((variable_at v true 0 8 6).mpr code))
    have actual := SourceInterpretation.read v (Source.Derives.impE (.conjL fields) pr)
    obtain ⟨s,fs,ns⟩ := get actual.1
    let e := s ::: v
    let h := @Fin.succ 9
    let zf := SourceInterpretation.zf hM e
    have omega : Source.Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.omega (h 0)) :=
      .hyp ((ConstructibleParameters.omega_at _ e (h 0)).mpr ow)
    have same : u = s := SourceInterpretation.read e (StructuralListFieldValues.unique zf (h 0) (h 1) (h 8) (h 7) 0 omega
      (SyntaxNumerals.range zf index (h 0) (h 8) omega (.hyp ((num_at e index (h 8)).mpr num)))
      (.hyp ((field_at e (h 0) (h 1) (h 8) (h 7)).mpr ((field_at v 0 1 8 7).mp actual.2))) (.hyp ((field_at e (h 0) (h 1) (h 8) 0).mpr fs)))
    exact ⟨c,cw,rfl,same.symm ▸ ns⟩
  exact ⟨X,Y,read (index := 0) ez vx mx lw left,read idx vy my rw' right,hq,HenkinMixedHeads.typed mix⟩

def Action.underBinder {D} : Action D → Action D
  | .parameters k b => .parameters (k+1) b
  | .rebase k b B => .rebase (k+1) b B
  | .openName k t b => .openName (k+1) t b

def Matches (w : (V).Domain) : Action (V).Domain → Operation (V).Domain → Prop
  | .parameters k scope,.mixed R _ a _ c d => scope = d ∧ Num (M := M) k c ∧
    ∀ i, i < k → HenkinBoundFields.Fixed (M := M) w R a i
  | .rebase k src dst,.rebase a b B => src = b ∧ dst = B ∧ Num (M := M) k a
  | .openName k name scope,.mixed R S a b c d => scope = b ∧ b = d ∧ Num (M := M) k c ∧
    (V).mem name w ∧ ∃ m t, NameTerm (M := M) w name b t ∧ Frame (M := M) w m c t a b c b R S
  | _,_ => False

include hM
theorem next_num {k a A} (na : Num (M := M) k a) (sa : (V).SuccessorOf A a) : Num (M := M) (k+1) A := by
  let v := a ::: A ::: Fin.elim0
  exact (num_at v (k+1) 1).mp (SourceInterpretation.read v (SyntaxNumeralSyntax.intro_succ
    (Γ := SourceInterpretation.valuation (V).mem v) k 1 0 (.hyp ((num_at v k 0).mpr na))
      (.hyp ((HenkinRebase.succ_at hM v 1 0).mpr sa))))

private theorem same_num {k a b} (na : Num (M := M) k a) (nb : Num (M := M) k b) : a = b := by
  let v := a ::: b ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxNumerals.unique (SourceInterpretation.zf hM v) k 0 1
    (.hyp ((num_at v k 0).mpr na)) (.hyp ((num_at v k 1).mpr nb)))

private theorem lift_succ {w R S a b c d A C K H} (h : Lift (M := M) w R S a b c d A C K H) :
    (V).SuccessorOf C c := by
  let v := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: Fin.elim0
  exact (HenkinRebase.succ_at hM v 8 5).mp (SourceInterpretation.read v (Source.Derives.conjR (.conjR
    (SyntaxCodedMixedBinderTyping.input_of_lifted (Γ := SourceInterpretation.valuation (V).mem v)
      0 1 2 3 4 5 6 7 8 9 10 (.hyp ((lift_at v 0 1 2 3 4 5 6 7 8 9 10).mpr h))))))

private theorem lift_frame {w R S a b c A C K H m t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (fr : Frame (M := M) w m c t a b c b R S) (hl : Lift (M := M) w R S a b c b A C K H) :
    Frame (M := M) w m C t A b C b K H := by
  let v := w ::: R ::: S ::: a ::: b ::: c ::: A ::: C ::: K ::: H ::: m ::: t ::: Fin.elim0
  exact (frame_at v 0 10 7 11 6 4 7 4 8 9).mp (SourceInterpretation.read v
    (InstantiateOperationFrameBinder.lifted (SourceInterpretation.zf hM v) 0 10 5 11 7 1 2 3 4 5 4 6 7 8 9
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((frame_at v 0 10 5 11 3 4 5 4 1 2).mpr fr))
      (.hyp ((HenkinRebase.succ_at hM v 7 5).mpr (lift_succ hM hl))) (.hyp ((lift_at v 0 1 2 3 4 5 4 6 7 8 9).mpr hl))))

private theorem match_under {w} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tag : Action (V).Domain) (src dst : Operation (V).Domain)
    (old : Matches (M := M) w tag src) (hl : under (M := M) w src dst) :
    Matches (M := M) w tag.underBinder dst := by
  cases tag <;> cases src <;> cases dst <;> try contradiction
  case parameters.mixed.mixed =>
    obtain ⟨rfl,rfl,lf⟩ := hl
    obtain ⟨rfl,num,fixed⟩ := old
    refine ⟨rfl,next_num hM num (lift_succ hM lf),?_⟩
    intro i small
    cases i with
    | zero => exact HenkinBoundFields.zero hM ow lf
    | succ j => exact HenkinBoundFields.succ hM ow lf (fixed j (by omega))
  case rebase.rebase.rebase =>
    obtain ⟨rfl,rfl,s⟩ := hl
    exact ⟨old.1,old.2.1,next_num hM old.2.2 s⟩
  case openName.mixed.mixed =>
    obtain ⟨rfl,rfl,lf⟩ := hl
    obtain ⟨rfl,rfl,num,nw,m,t,nm,frame⟩ := old
    exact ⟨rfl,rfl,next_num hM num (lift_succ hM lf),nw,m,t,nm,lift_frame hM ow frame lf⟩

def MatchList (w : (V).Domain) : List (Action (V).Domain) → List (Operation (V).Domain) → Prop
  | .nil, .nil => True
  | a :: A,b :: B => Matches (M := M) w a b ∧ MatchList w A B
  | _,_ => False

theorem match_lift {w} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tags : List (Action (V).Domain)) {src dst}
    (old : MatchList (M := M) w tags src) (hl : lifts (M := M) w src dst) :
    MatchList (M := M) w (tags.map Action.underBinder) dst := by
  induction tags generalizing src dst with
  | nil => cases src <;> cases dst <;> trivial
  | cons t ts ih =>
    cases src with
    | nil => contradiction
    | cons a as =>
      cases dst with
      | nil => contradiction
      | cons b bs => exact ⟨match_under hM ow t a b old.1 hl.1,ih old.2 hl.2⟩

omit hM in
theorem match_append {w} (tags : List (Action (V).Domain)) {src suffix tail}
    (h : MatchList (M := M) w tags src) (last_ : MatchList (M := M) w suffix tail) :
    MatchList (M := M) w (tags ++ suffix) (src ++ tail) := by
  induction tags generalizing src with
  | nil => cases src <;> first | exact last_ | contradiction
  | cons t ts ih =>
    cases src with
    | nil => contradiction
    | cons a as => exact ⟨h.1,ih h.2⟩

def AtDepth (w : (V).Domain) (k : Nat) (b : (V).Domain) (l r : Slot (V).Domain) (p : (V).Domain) :=
  ∃ a, Num (M := M) k a ∧ Membership (M := M) w a b l r p

private theorem take_step {w tags ops tag p q}
    (cert : MatchList (M := M) w (tag :: tags) ops) (walk : run hM w ops p q) :
    ∃ op rest n, Matches (M := M) w tag op ∧ step hM w op p n ∧
      MatchList (M := M) w tags rest ∧ run hM w rest n q := by
  cases ops with
  | nil => contradiction
  | cons op rest =>
    obtain ⟨n,h,wk⟩ := walk
    exact ⟨op,rest,n,cert.1,h,cert.2,wk⟩

private theorem at_move {w depth b B l r p q op} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (source : AtDepth (M := M) w depth b l r p) (tag : Matches (M := M) w (.rebase depth b B) op)
    (walk : step hM w op p q) : AtDepth (M := M) w depth B l r q := by
  cases op with
  | mixed => contradiction
  | rebase a b' B' =>
    obtain ⟨rfl,rfl,na⟩ := tag
    obtain ⟨a',na',x,y,⟨i,iw,li,xi⟩,⟨j,jw,rj,yj⟩,hp,tp⟩ := source
    obtain rfl := same_num hM na na'
    let v := w ::: a ::: Fin.elim0
    have aw := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) depth 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v depth 1).mpr na)))
    obtain ⟨X,Y,hx,hy,hq⟩ := HenkinAtomicRebase.rebase_operands hM ow aw iw jw xi yj hp tp walk
    exact ⟨a,na,X,Y,⟨i,iw,li,hx⟩,⟨j,jw,rj,hy⟩,hq,HenkinRebase.rebased_typed hM walk⟩

private theorem at_open {w k name b l r p q op} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (source : AtDepth (M := M) w (k+1) b l r p) (tag : Matches (M := M) w (.openName k name b) op)
    (walk : step hM w op p q) : AtDepth (M := M) w k b
      (HenkinOpeningTerms.openSlot k name l) (HenkinOpeningTerms.openSlot k name r) q := by
  cases op with
  | rebase => contradiction
  | mixed R S a src c dst =>
    obtain ⟨rfl,rfl,nc,nw,m,t,nt,fr⟩ := tag
    let v := w ::: m ::: c ::: t ::: a ::: b ::: R ::: S ::: Fin.elim0
    have sa := (HenkinRebase.succ_at hM v 4 2).mp (SourceInterpretation.read v
      (InstantiateOperationFrameSyntax.source_successor (Γ := SourceInterpretation.valuation (V).mem v) 0 1 2 3 4 5 2 5 6 7
        (.hyp ((frame_at v 0 1 2 3 4 5 2 5 6 7).mpr fr))))
    obtain ⟨a',na',x,y,hx,hy,hd,_⟩ := source
    obtain rfl := same_num hM (next_num hM nc sa) na'
    obtain ⟨X,Y,hq,mx,my⟩ := HenkinMixedHeads.atom hM ow hd walk
    obtain ⟨X',fx,readX⟩ := HenkinOpeningTerms.open_term hM ow fr nc nw nt hx
    obtain ⟨Y',fy,readY⟩ := HenkinOpeningTerms.open_term hM ow fr nc nw nt hy
    obtain rfl := HenkinMixedHeads.term_unique hM ow mx fx
    obtain rfl := HenkinMixedHeads.term_unique hM ow my fy
    exact ⟨c,nc,X,Y,readX,readY,hq,HenkinMixedHeads.typed walk⟩

/-- The table descent and the three actual name instantiations in the original
Separation template, listed in the order in which they act on its atoms. -/
def pointActions {D : Type} (b parentScope setScope stage parent set arg : D) : List (Action D) :=
  [.parameters 3 b,.rebase 3 b parentScope,.openName 2 parent parentScope,
   .rebase 2 parentScope setScope,.openName 1 set setScope,.rebase 1 setScope stage,.openName 0 arg stage]

private theorem at_pair {w b B k name l r p q tail ops} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (source : AtDepth (M := M) w (k+1) b l r p)
    (tags : MatchList (M := M) w (.rebase (k+1) b B :: .openName k name B :: tail) ops)
    (walk : run hM w ops p q) :
    ∃ out rest, AtDepth (M := M) w k B (HenkinOpeningTerms.openSlot k name l) (HenkinOpeningTerms.openSlot k name r) out ∧
      MatchList (M := M) w tail rest ∧ run hM w rest out q := by
  obtain ⟨_,_,_,tag,rb,more,next⟩ := take_step hM tags walk
  obtain ⟨_,rest,out,head,sub,cert,remaining⟩ := take_step hM more next
  exact ⟨out,rest,at_open hM ow (at_move hM ow source tag rb) head sub,cert,remaining⟩

theorem at_names (isParent : Bool) {w z xs n b ps cs s parent set arg ops q}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (nat : ∀ j, (V).mem (xs j) w)
    (val : Value (M := M) (ForcingCollectionPoint.boundMember (if isParent then 2 else 1)) w xs n)
    (tags : MatchList (M := M) w (pointActions b ps cs s parent set arg) ops)
    (walk : run hM w ops n q) : Membership (M := M) w z s (.inr arg) (.inr (if isParent then parent else set)) q := by
  let k := if isParent then 2 else 1
  have small : k < 3 := by cases isParent <;> decide
  obtain ⟨i,_,num⟩ := numeral hM k ow
  obtain ⟨op,_,out,tag,first,cert,more⟩ := take_step hM tags walk
  have start : AtDepth (M := M) w 3 b (.inl 0) (.inl k) out := by
    cases op with
    | rebase => contradiction
    | mixed R S a _ c d =>
      obtain ⟨rfl,nc,fields⟩ := tag
      exact ⟨c,nc,after_parameters hM k ow ez num nat val (fields 0 (by decide)) (fields k small) first⟩
  obtain ⟨_,_,p₁,c₁,s₁⟩ := at_pair hM ow start cert more
  obtain ⟨_,_,p₂,c₂,s₂⟩ := at_pair hM ow p₁ c₁ s₁
  obtain ⟨n',rest,p₃,c₃,s₃⟩ := at_pair hM ow p₂ c₂ s₂
  cases rest with
  | cons => contradiction
  | nil =>
    obtain rfl := s₃
    obtain ⟨Z,hZ,read⟩ := p₃
    obtain rfl := same_num hM hZ (show Num (M := M) 0 z from ez)
    cases isParent <;> exact read

end PPAC.Migration.CheckerPointMembership
