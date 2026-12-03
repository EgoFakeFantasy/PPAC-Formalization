import PPAC.Migration.CheckerRelocatedQuery
import PPAC.Migration.CheckerGuardTruth
import PPAC.Migration.HenkinNameList

namespace PPAC.Migration.CheckerGuardAssignment
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations
open CheckerNamedOpening (NamedField Column Direct prefixNames)
open CheckerGuardTruth (NamedTable)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem table {w E b L len names k} {values : Fin k → (V).Domain}
    (nl : Num (M := M) k len) (col : Column (M := M) w len b L names)
    (slots : ∀ i : Fin k, ∃ j c, Num (M := M) i.val j ∧ (V).mem c w ∧ (V).PairMember I c (values i) E ∧ names j c) :
    NamedTable hM w E b L values := by
  intro i
  obtain ⟨j,c,nj,cw,eqr,name⟩ := slots i
  let v := j ::: len ::: Fin.elim0
  have range : (V).mem j len := SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) i.val k i.isLt
    0 1 (.hyp ((num_at v _ 0).mpr nj)) (.hyp ((num_at v _ 1).mpr nl)))
  obtain ⟨t,field,named⟩ := col j range c cw name
  refine ⟨c,t,cw,named,eqr,?_⟩
  intro m nm
  let en := j ::: m ::: Fin.elim0
  have eq : j = m := SourceInterpretation.read en (SyntaxNumerals.unique (SourceInterpretation.zf hM en) i.val 0 1
    (.hyp ((num_at en _ 0).mpr nj)) (.hyp ((num_at en _ 1).mpr nm)))
  exact eq ▸ field

/-- Opening a later binder preserves the denotations of all entries in a
fixed-width free table, including when its permanent names are rebased. -/
theorem named_at_later_column {w E b s old next len k} {values : Fin k → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (width : Num (M := M) k len)
    (previous : NamedTable hM w E b old values)
    (later : Column (M := M) w len s next (NamedField (M := M) w b old)) :
    NamedTable hM w E s next values := by
  apply table hM width later
  intro i
  obtain ⟨j,_,num⟩ := numeral hM i.val ow
  obtain ⟨c,t,cw,name,rep,atPos⟩ := previous i
  exact ⟨j,c,num,cw,rep,t,atPos j num,name⟩

include hM in
private theorem sum_next {w a A i j} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (iw : (V).mem i w) (su : (V).SuccessorOf A a) (sum : HenkinIndex.Sum (M := M) w a i j) :
    (V).mem A w ∧ ∃ J, (V).SuccessorOf J j ∧ HenkinIndex.Sum (M := M) w A i J := by
  obtain ⟨J,sJ⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) j
  let v : Fin 6 → (V).Domain := w ::: a ::: A ::: i ::: j ::: J ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have ss : Source.Derives Γ (OmegaSyntax.successor 2 1) := .hyp ((HenkinRebase.succ_at hM v 2 1).mpr su)
  have ha : Source.Derives Γ (.mem 1 0) := by apply Source.Derives.hyp; exact aw
  have hi : Source.Derives Γ (.mem 3 0) := by apply Source.Derives.hyp; exact iw
  have Aw := OmegaStructureAlgebra.successor_member (Γ := Γ) 0 2 1 (ZFContext.arithmetic zf).base.extensionality hw ha ss
  have rev := ZFArithmetic.add_commute zf 0 1 3 4 hw ha hi (.hyp ((HenkinIndex.sum_at v 0 1 3 4).mpr sum))
  have next := ZFArithmetic.add_succ_backward zf 0 3 1 2 4 5 hw hi ha ss rev (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sJ))
  exact ⟨SourceInterpretation.read v Aw,J,sJ,(HenkinIndex.sum_at v 0 2 3 5).mp
    (SourceInterpretation.read v (ZFArithmetic.add_commute zf 0 3 2 5 hw hi Aw next))⟩

def Suffix (w E src : (V).Domain) (seed : (V).Domain → (V).Domain → Prop) (values : Fin 42 → (V).Domain) :=
  ∀ i : Fin 42, ∃ j k c, Num (M := M) i.val j ∧ HenkinIndex.Sum (M := M) w src j k ∧
    (V).mem c w ∧ (V).PairMember I c (values i) E ∧ seed k c

/-- The initial ground assignment uses the same representative whenever
two parameter slots contain the same ground element. -/
def CanonicalSuffix (w E src : (V).Domain) (seed : (V).Domain → (V).Domain → Prop) (values : Fin 42 → (V).Domain) :=
  ∀ i : Fin 42, ∃ j k, Num (M := M) i.val j ∧ HenkinIndex.Sum (M := M) w src j k ∧
    (V).mem (values i) w ∧ (V).PairMember I (values i) (values i) E ∧ seed k (values i)

theorem CanonicalSuffix.toSuffix {w E src seed values} (h : CanonicalSuffix hM w E src seed values) : Suffix hM w E src seed values := by
  intro i
  obtain ⟨j,k,idx,shift,cw,rep,named⟩ := h i
  exact ⟨j,k,values i,idx,shift,cw,rep,named⟩

include hM in
private theorem shifted {w z src s₁ s₂ sw j k c} {seed : (V).Domain → (V).Domain → Prop}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (srcNat : (V).mem src w) (jw : (V).mem j w)
    (s1 : (V).SuccessorOf s₁ src) (s2 : (V).SuccessorOf s₂ s₁) (s3 : (V).SuccessorOf sw s₂)
    (sum : HenkinIndex.Sum (M := M) w src j k) (atK : seed k c) (a p pair : (V).Domain) :
    ∃ idx, HenkinIndex.Sum (M := M) w sw j idx ∧ prefixNames (M := M) z seed [a,p,pair] idx c := by
  obtain ⟨w₁,k₁,t₁,sum₁⟩ := sum_next hM ow srcNat jw s1 sum
  obtain ⟨w₂,k₂,t₂,sum₂⟩ := sum_next hM ow w₁ jw s2 sum₁
  obtain ⟨_,k₃,t₃,sum₃⟩ := sum_next hM ow w₂ jw s3 sum₂
  exact ⟨k₃,sum₃,Or.inr ⟨k₂,t₃,Or.inr ⟨k₁,t₂,Or.inr ⟨k,t₁,atK⟩⟩⟩⟩

/-- Recover the permanent name in each of the 42 appended slots from
the actual parameter function and the actual initial code table. -/
theorem canonical_suffix {w z F H P T X E R K B carrier f src count b D values}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B) (cw : (V).mem count w)
    (fn : (V).IsSetFunctionFromTo I f w carrier) (inK : ∀ j, (V).mem (values j) K)
    (slots : ∀ j : Fin 42, ∃ number i, Num (M := M) j.val number ∧ HenkinIndex.Sum (M := M) w src number i ∧
      (V).mem i count ∧ (V).PairMember I i (values j) f)
    (fields : ∀ i, (V).mem i count → ∀ t, HenkinNameList.Field (M := M) w D i t ↔
      ∃ c, (V).PairMember I i c f ∧ NameTerm (M := M) w c b t) :
    CanonicalSuffix hM w E src (NamedField (M := M) w b D) values := by
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  intro j
  obtain ⟨n,i,num,sum,inside,edge⟩ := slots j
  have rep := ((quot.names _).mp (inK j)).1
  have iw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive count cw i inside
  let v := w ::: D ::: i ::: Fin.elim0
  obtain ⟨t,_,field⟩ := SourceInterpretation.read v (StructuralListFieldValues.exists_value (SourceInterpretation.zf hM v)
    0 1 2 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)) (.hyp iw))
  let en := Fin.lastCases (motive := fun _ => (V).Domain) t v
  have fd := (field_at en (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)).mp field
  obtain ⟨c,ec,named⟩ := (fields i inside t).mp fd
  have eq : c = values j := fn.1.2 _ _ _ ec edge
  exact ⟨n,i,num,sum,((d.names _).mp rep).1,HenkinCongruence.refl hM d rep,t,fd,eq ▸ named⟩

theorem suffix {w z F H P T X E R K B carrier f src count b D values}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B) (cw : (V).mem count w)
    (fn : (V).IsSetFunctionFromTo I f w carrier) (inK : ∀ j, (V).mem (values j) K)
    (slots : ∀ j : Fin 42, ∃ number i, Num (M := M) j.val number ∧ HenkinIndex.Sum (M := M) w src number i ∧
      (V).mem i count ∧ (V).PairMember I i (values j) f)
    (fields : ∀ i, (V).mem i count → ∀ t, HenkinNameList.Field (M := M) w D i t ↔
      ∃ c, (V).PairMember I i c f ∧ NameTerm (M := M) w c b t) :
    Suffix hM w E src (NamedField (M := M) w b D) values := by
  exact (canonical_suffix hM d quot cw fn inK slots fields).toSuffix hM

/-- Read the actual result of the compiled guard, with the three opening
witnesses followed by the same internally indexed background assignment. -/
theorem query {w z F H P T X E R src s₁ s₂ sw three f condSlot stage raw out seed}
    (d : Data hM w z F H P T X E R) (reached : Reached hM H stage)
    (srcNat : (V).mem src w) (s1 : (V).SuccessorOf s₁ src) (s2 : (V).SuccessorOf s₂ s₁) (s3 : (V).SuccessorOf sw s₂)
    (n3 : Num (M := M) 3 three) (nf : Num (M := M) 42 f) (vals : Fin 45 → (V).Domain) (reps : Fin 3 → (V).Domain)
    (eqr : ∀ i : Fin 3, (V).PairMember I (reps i) (vals (Fin.natAdd 42 i)) E)
    (background : Suffix hM w E src seed (fun i => vals (i.castAdd 3)))
    (direct : let bound := prefixNames (M := M) z seed [reps 0,reps 1,reps 2]
      Direct (M := M) w z three f stage raw out bound (CheckerRelocatedQuery.FreeNames (M := M) w sw f condSlot bound)) :
    CheckerGuardTruth.Query hM w z E H three raw stage out vals := by
  obtain ⟨D,S,mix,bd,fr⟩ := direct
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨one,so⟩ := KP.exists_successor (ZF.modelsKP zf) z
  obtain ⟨two,st⟩ := KP.exists_successor (ZF.modelsKP zf) one
  let env := z ::: one ::: two ::: Fin.elim0
  have zero : Num (M := M) 0 z := d.zero
  have n1 := (num_at env 1 1).mp (SourceInterpretation.read env (SyntaxNumeralSyntax.intro_succ
    (Γ := SourceInterpretation.valuation (V).mem env) 0 1 0 (.hyp d.zero) (.hyp ((HenkinRebase.succ_at hM env 1 0).mpr so))))
  have n2 := (num_at env 2 2).mp (SourceInterpretation.read env (SyntaxNumeralSyntax.intro_succ
    (Γ := SourceInterpretation.valuation (V).mem env) 1 2 1 (.hyp ((num_at env 1 1).mpr n1)) (.hyp ((HenkinRebase.succ_at hM env 2 1).mpr st))))
  let bound := prefixNames (M := M) z seed [reps 0,reps 1,reps 2]
  have bslots (i : Fin 3) : ∃ j, Num (M := M) i.val j ∧ bound j (reps i) := by
    refine Fin.cases ⟨z,zero,Or.inl ⟨rfl,rfl⟩⟩ (fun k => ?_) i
    refine Fin.cases ⟨one,n1,Or.inr ⟨z,so,Or.inl ⟨rfl,rfl⟩⟩⟩ (fun l => ?_) k
    have eq : l = 0 := Fin.ext (by omega)
    subst l
    exact ⟨two,n2,Or.inr ⟨one,st,Or.inr ⟨z,so,Or.inl ⟨rfl,rfl⟩⟩⟩⟩
  refine ⟨reached,f,D,S,nf,table hM n3 bd ?_,table hM nf fr ?_,mix⟩
  · intro i
    obtain ⟨j,num,name⟩ := bslots i
    exact ⟨j,reps i,num,((d.names _).mp (((d.equality _ _).mp (eqr i)).1)).1,eqr i,name⟩
  · intro i
    obtain ⟨j,k,c,num,sum,cw,eqr',atK⟩ := background i
    let v := w ::: j ::: f ::: Fin.elim0
    have jw : (V).mem j w := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) i.val 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)) (.hyp ((num_at v _ 1).mpr num)))
    have small : (V).mem j f := SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) i.val 42 i.isLt 1 2
      (.hyp ((num_at v _ 1).mpr num)) (.hyp ((num_at v 42 2).mpr nf)))
    have ne : j ≠ f := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) f (eq ▸ small)
    obtain ⟨idx,atIdx,name⟩ := shifted (z := z) hM d.omega srcNat jw s1 s2 s3 sum atK (reps 0) (reps 1) (reps 2)
    exact ⟨j,c,num,cw,eqr',idx,(fun h => False.elim (ne h)),fun _ => atIdx,name⟩

/-- The force program puts the actual condition in slot 41. Its forty
ground parameters and condition carrier come from the original assignment. -/
theorem body_query {w z F H P T X E R src s₁ s₂ sw f selected condSlot stage forced out seed a p pair condition}
    (d : Data hM w z F H P T X E R) (srcNat : (V).mem src w)
    (s1 : (V).SuccessorOf s₁ src) (s2 : (V).SuccessorOf s₂ s₁) (s3 : (V).SuccessorOf sw s₂)
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 selected) (n1 : Num (M := M) 1 condSlot)
    (ce : (V).PairMember I p condition E) (values : Fin 42 → (V).Domain) (background : Suffix hM w E src seed values)
    (direct : let bound := prefixNames (M := M) z seed [a,p,pair]
      Direct (M := M) w z sw f stage forced out bound (CheckerRelocatedQuery.FreeNames (M := M) w sw selected condSlot bound)) :
    let bound := prefixNames (M := M) z seed [a,p,pair]
    ∃ D S, Mixed (M := M) w D S sw f z stage forced out ∧ Column (M := M) w sw stage D bound ∧
      Column (M := M) w f stage S (CheckerRelocatedQuery.FreeNames (M := M) w sw selected condSlot bound) ∧
      NamedTable hM w E stage S (Fin.lastCases condition (fun i : Fin 41 => values i.castSucc)) := by
  obtain ⟨D,S,mix,bd,fr⟩ := direct
  refine ⟨D,S,mix,bd,fr,table hM nf fr ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · obtain ⟨one,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) z
    let v : Fin 3 → (V).Domain := z ::: one ::: condSlot ::: Fin.elim0
    have num := SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem v) 0 1 0
      (.hyp d.zero) (.hyp ((HenkinRebase.succ_at hM v 1 0).mpr su))
    have same : one = condSlot := SourceInterpretation.read v (SyntaxNumerals.unique (SourceInterpretation.zf hM v) 1 1 2
      num (.hyp ((num_at v 1 2).mpr n1)))
    subst condSlot
    have pw := ((d.names _).mp (((d.equality _ _).mp ce).1)).1
    simpa only [Fin.lastCases_last,Fin.val_last] using
      (show ∃ idx c, Num (M := M) 41 idx ∧ (V).mem c w ∧ (V).PairMember I c condition E ∧
          CheckerRelocatedQuery.FreeNames (M := M) w sw selected one (prefixNames (M := M) z seed [a,p,pair]) idx c from
        ⟨selected,p,nj,pw,ce,one,fun _ => rfl,fun h => False.elim (h rfl),Or.inr ⟨z,su,Or.inl ⟨rfl,rfl⟩⟩⟩)
  · obtain ⟨idx,k,c,num,sum,cw,eqr,name⟩ := background j.castSucc
    let v : Fin 3 → (V).Domain := w ::: idx ::: selected ::: Fin.elim0
    have iw : (V).mem idx w := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) j.val 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)) (.hyp ((num_at v _ 1).mpr num)))
    have lt : (V).mem idx selected := SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v)
      j.val 41 j.isLt 1 2 (.hyp ((num_at v _ 1).mpr num)) (.hyp ((num_at v 41 2).mpr nj)))
    have ne : idx ≠ selected := fun h => KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) selected (h ▸ lt)
    obtain ⟨n,offset,atN⟩ := shifted (z := z) hM d.omega srcNat iw s1 s2 s3 sum name a p pair
    exact ⟨idx,c,num,cw,(by simpa only [Fin.lastCases_castSucc] using eqr),n,fun h => False.elim (ne h),fun _ => offset,atN⟩

def Aligned (w f j k S : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: f ::: j ::: k ::: S ::: Fin.elim0) (ForcingPPLeaf.carrierAlignment 0 1 2 3 4)

theorem aligned_at {m} (v : Fin m → (V).Domain) (w f j k S : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingPPLeaf.carrierAlignment w f j k S) ↔
      Aligned (M := M) (v w) (v f) (v j) (v k) (v S) := by
  let r : Fin 5 → Fin m := w ::: f ::: j ::: k ::: S ::: Fin.elim0
  have eq := ForcingPPLeaf.carrierAlignment_rename (0 : Fin 5) 1 2 3 4 r
  change _ = ForcingPPLeaf.carrierAlignment w f j k S at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Aligned,map_cons,map_nil]

/-- Slots 33 and 40 of the projected free column contain the identical
Henkin term for the ground poset, as required by the source comparison. -/
theorem alignment {w z E src A B sw f j k selected stage S a p pair seed values}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (srcNat : (V).mem src w)
    (s₁ : (V).SuccessorOf A src) (s₂ : (V).SuccessorOf B A) (s₃ : (V).SuccessorOf sw B)
    (n42 : Num (M := M) 42 f) (n41 : Num (M := M) 41 j) (n40 : Num (M := M) 40 k)
    (source : CanonicalSuffix hM w E src seed values) (same : values 33 = values 40)
    (free : Column (M := M) w f stage S (CheckerRelocatedQuery.FreeNames (M := M) w sw j selected
      (prefixNames (M := M) z seed [a,p,pair]))) : Aligned (M := M) w f j k S := by
  have get (u : Fin 41) :
      ∃ i t, Num (M := M) u.val i ∧ (V).mem i f ∧ i ≠ j ∧ (V).mem (values u.castSucc) w ∧
        Field (M := M) w S i t ∧ NameTerm (M := M) w (values u.castSucc) stage t := by
    obtain ⟨i,l,idx,sum,cw,_,name⟩ := source u.castSucc
    let v := w ::: i ::: f ::: j ::: Fin.elim0
    let zf := SourceInterpretation.zf hM v
    have om : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
      .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
    have num : Source.Derives (SourceInterpretation.valuation (V).mem v) (SyntaxNumeralSyntax.numeral u.val 1) :=
      .hyp ((num_at v _ 1).mpr idx)
    have nw : (V).mem i w := SourceInterpretation.read v (SyntaxNumerals.range zf u.val 0 1 om num)
    have small : (V).mem i f := SourceInterpretation.read v (SyntaxNumerals.less zf u.val 42 (by omega)
      1 2 num (.hyp ((num_at v 42 2).mpr n42)))
    have earlier : (V).mem i j := SourceInterpretation.read v (SyntaxNumerals.less zf u.val 41 u.isLt
      1 3 num (.hyp ((num_at v 41 3).mpr n41)))
    have ne : i ≠ j := fun e => KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) j (e ▸ earlier)
    obtain ⟨offset,atOffset,actual⟩ := shifted (z := z) hM ow srcNat nw s₁ s₂ s₃ sum name a p pair
    obtain ⟨term,field,nt⟩ := free i small _ cw ⟨offset,fun e => False.elim (ne e),fun _ => atOffset,actual⟩
    exact ⟨i,term,idx,small,ne,cw,field,nt⟩
  obtain ⟨i,t,num,inf,ij,_,left,lt⟩ := get 33
  obtain ⟨k',s,nk,kin,kj,cw,right,rt⟩ := get 40
  let counts := k' ::: k ::: Fin.elim0
  have unique : k' = k := SourceInterpretation.read counts (SyntaxNumerals.unique (SourceInterpretation.zf hM counts)
    40 0 1 (.hyp ((num_at counts 40 0).mpr nk)) (.hyp ((num_at counts 40 1).mpr n40)))
  subst k'
  have termEq : t = s := HenkinAtoms.name_unique hM ow cw (same ▸ lt) rt
  subst s
  let v := w ::: f ::: j ::: k ::: S ::: i ::: t ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have fields : Source.Derives Γ (ForcingPPLeaf.carrierAlignmentData 0 1 2 3 4 5 6) :=
    .conjI (.conjI (.hyp ((num_at v 33 5).mpr num)) (.conjI (.hyp ((field_at v 0 4 5 6).mpr left))
      (.hyp ((field_at v 0 4 3 6).mpr right))))
      (.conjI (.hyp inf) (.conjI (.hyp kin) (.conjI (.hyp ij) (.hyp kj))))
  exact (aligned_at v 0 1 2 3 4).mp (SourceInterpretation.read v (ForcingPPLeaf.carrier_alignment_intro 0 1 2 3 4 5 6 fields))

end PPAC.Migration.CheckerGuardAssignment
