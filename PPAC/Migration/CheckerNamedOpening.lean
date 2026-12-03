import PPAC.Migration.HenkinQueryRebase
import PPAC.Migration.HenkinQuotientTruth
import PPAC.Migration.ForcingPreorderPrefix
import PPAC.Migration.Internal.TypedArgumentListCases
import PPAC.Migration.CheckerAtomReading

namespace PPAC.Migration.CheckerNamedOpening
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinExistentialTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

/-- The actual closed query and its actual named output in a later scope. -/
def Instance (all_ : Bool) (w z b q B rep output : (V).Domain) :=
  HenkinRebase.Typed (M := M) w z B output ∧ ∃ u one t moved, (V).SuccessorOf one z ∧
    HenkinExistential.Quantified (M := M) all_ w u q ∧ NameTerm (M := M) w rep B t ∧
    HenkinRebase.Rebased hM w one b u B moved ∧ Inst (M := M) w z B one t moved output

def NamedField (w b L i c : (V).Domain) := ∃ t, Field (M := M) w L i t ∧ NameTerm (M := M) w c b t

def Column (w a b L : (V).Domain) (names : (V).Domain → (V).Domain → Prop) :=
  ∀ i, (V).mem i a → ∀ c, (V).mem c w → names i c → NamedField (M := M) w b L i c

def Direct (w z a f b raw q : (V).Domain) (bound free : (V).Domain → (V).Domain → Prop) :=
  ∃ D S, Mixed (M := M) w D S a f z b raw q ∧ Column (M := M) w a b D bound ∧ Column (M := M) w f b S free

def push (z name : (V).Domain) (previous : (V).Domain → (V).Domain → Prop) (i c : (V).Domain) :=
  (i = z ∧ c = name) ∨ ∃ j, (V).SuccessorOf i j ∧ previous j c

def prefixNames (z : (V).Domain) (seed : (V).Domain → (V).Domain → Prop) :
    List (V).Domain → (V).Domain → (V).Domain → Prop
  | .nil => seed
  | .cons name rest => push (M := M) z name (prefixNames z seed rest)

theorem root {w z a f b D S raw q} (mix : Mixed (M := M) w D S a f z b raw q) :
    Direct (M := M) w z a f b raw q (NamedField (M := M) w b D) (NamedField (M := M) w b S) :=
  ⟨D,S,mix,fun _ _ _ _ h => h,fun _ _ _ _ h => h⟩

def Cons (w head tail list : (V).Domain) := Source.Formula.Realize (V).mem (w ::: head ::: tail ::: list ::: Fin.elim0)
  (StructuralListSyntax.consCode 0 1 2 3)

theorem cons_at {n} (v : Fin n → (V).Domain) (w h t l : Fin n) :
    Source.Formula.Realize (V).mem v (StructuralListSyntax.consCode w h t l) ↔ Cons (M := M) (v w) (v h) (v t) (v l) := by
  let r : Fin 4 → Fin n := w ::: h ::: t ::: l ::: Fin.elim0
  have eq := StructuralListSyntax.consCode_rename (0 : Fin 4) 1 2 3 r
  change _ = StructuralListSyntax.consCode w h t l at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Cons,map_cons,map_nil]

attribute [local irreducible] Cons Mixed NameTerm HenkinRebase.Typed HenkinRebase.Rebased Inst

include hM in
private theorem at_cons (all_ : Bool) {w z a f B A one D S t raw x Q u out}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (su : (V).SuccessorOf A a) (src : HenkinExistential.Quantified (M := M) all_ w x raw)
    (dst : HenkinExistential.Quantified (M := M) all_ w u Q) (mix : Mixed (M := M) w D S a f z B raw Q)
    (ins : Inst (M := M) w z B one t u out) :
    (V).mem a w ∧ (V).mem t w ∧ (V).mem D w ∧ ∃ L, Cons (M := M) w t D L ∧ Mixed (M := M) w L S A f z B x out := by
  let v := w ::: z ::: a ::: f ::: B ::: A ::: one ::: D ::: S ::: t ::: raw ::: x ::: Q ::: u ::: out ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have run : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted 0 7 8 2 3 1 4 10 12) :=
    .hyp ((mixed_at v 0 7 8 2 3 1 4 10 12).mpr mix)
  have lists := Source.Derives.conjL (SyntaxMixedFormulaJudgment.legal 0 7 8 2 3 1 4 10 12 run)
  have native : Source.Derives Γ (SyntaxTopFormulaSyntax.instantiated 0 1 4 6 9 13 14) := .hyp ((inst_at v 0 1 4 6 9 13 14).mpr ins)
  have ht := SyntaxTerms.range zf 0 1 4 9 hw (.conjL (.conjL (SyntaxTopFormulaTyping.instantiate_input zf 0 1 4 6 9 13 14 hw native)))
  have hd := Source.Derives.conjL (.conjL (.conjR (.conjR (.conjL lists))))
  obtain ⟨L,_,cap⟩ := SourceInterpretation.read v (StructuralConsCore.exists_cons zf 0 9 7 hw ht hd)
  let ext := Fin.lastCases (motive := fun _ => (V).Domain) L v
  let old := @Fin.castSucc 15
  let last := Fin.last 15
  have cons := (cons_at ext (old 0) (old 9) (old 7) last).mp cap
  have out' := ForcingPreorderPrefix.quantified_step (SourceInterpretation.zf hM ext) all_ (old 0) (old 1) (old 2) (old 3)
    (old 4) (old 5) (old 6) (old 7) (old 8) (old 9) last (old 10) (old 11) (old 12) (old 13) (old 14)
    (.hyp ((ConstructibleParameters.omega_at _ ext (old 0)).mpr ow)) (.hyp ez)
    (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ (.hyp ((mixed_at ext (old 0) (old 7) (old 8)
      (old 2) (old 3) (old 1) (old 4) (old 10) (old 12)).mpr mix))))
    (.hyp ((HenkinRebase.succ_at hM ext (old 5) (old 2)).mpr su)) (.hyp cap)
    (.hyp ((HenkinExistential.quantified_at ext all_ (old 0) (old 11) (old 10)).mpr src))
    (.hyp ((HenkinExistential.quantified_at ext all_ (old 0) (old 13) (old 12)).mpr dst))
    (.hyp ((mixed_at ext (old 0) (old 7) (old 8) (old 2) (old 3) (old 1) (old 4) (old 10) (old 12)).mpr mix))
    (.hyp ((inst_at ext (old 0) (old 1) (old 4) (old 6) (old 9) (old 13) (old 14)).mpr ins))
  exact ⟨SourceInterpretation.read v (.conjL (.conjL lists)),SourceInterpretation.read v ht,SourceInterpretation.read v hd,L,cons,
    (mixed_at ext (old 0) last (old 8) (old 5) (old 3) (old 1) (old 4) (old 11) (old 14)).mp (SourceInterpretation.read ext (.conjR out'))⟩

include hM in
theorem column_cons {w z a A b name t D L names} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ y, ¬ (V).mem y z) (aw : (V).mem a w) (su : (V).SuccessorOf A a)
    (tw : (V).mem t w) (dw : (V).mem D w) (cap : Cons (M := M) w t D L)
    (named : NameTerm (M := M) w name b t) (old : Column (M := M) w a b D names) :
    Column (M := M) w A b L (push (M := M) z name names) := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro i hi c cw slot
  rcases slot with ⟨rfl,rfl⟩ | ⟨j,sj,previous⟩
  · let v := w ::: t ::: D ::: L ::: i ::: Fin.elim0
    exact ⟨t,(field_at v 0 3 4 1).mp (SourceInterpretation.read v (StructuralListFieldCons.zero_value
      (SourceInterpretation.zf hM v) 0 1 2 3 4 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp tw)
      (.hyp dw) (.hyp ((cons_at v 0 1 2 3).mpr cap)) (.hyp ez))),named⟩
  · have ji := (sj j).mpr (Or.inr (fun _ => Iff.rfl))
    have ja := ((su i).mp hi).elim (fun ia => (hw.members_areOrdinals zf a aw).transitive i ia j ji) (fun eq => (eq j).mp ji)
    obtain ⟨u,field,nt⟩ := old j ja c cw previous
    let v := w ::: t ::: D ::: L ::: j ::: i ::: u ::: Fin.elim0
    exact ⟨u,(field_at v 0 3 5 6).mp (SourceInterpretation.read v (StructuralListFieldCons.successor_backward
      (SourceInterpretation.zf hM v) 0 1 2 3 4 5 6 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
      (.hyp tw) (.hyp dw) (.hyp ((hw.isOrdinal zf).transitive a aw j ja)) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sj))
      (.hyp ((cons_at v 0 1 2 3).mpr cap)) (.hyp ((field_at v 0 2 4 6).mpr field)))),nt⟩

include hM in
theorem zero_below {w z a A} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (aw : (V).mem a w) (su : (V).SuccessorOf A a) : (V).mem z A := by
  let v := w ::: a ::: A ::: z ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxIndexLiftOrder.zero_member (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr su)) (.hyp ez))

include hM in
private theorem split_table {w z a A b L} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (su : (V).SuccessorOf A a) (tab : Table (M := M) w A z b L) :
    ∃ t D, (V).mem t w ∧ (V).mem D w ∧ Cons (M := M) w t D L ∧ Term (M := M) w z b t ∧ Table (M := M) w a z b D := by
  let v := w ::: A ::: z ::: b ::: L ::: a ::: Fin.elim0
  have either := SourceInterpretation.read v (TypedArgumentListCases.forward (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((table_at v 0 1 2 3 4).mpr tab)))
  rcases either with nil | some
  · exact (nil.2.1 a su.predecessor_mem).elim
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 2 (v := v) (p := TypedArgumentListCases.consBody 0 1 2 3 4) some
  let r := @HornBinderSyntax.old 6 2
  let u := @HornBinderSyntax.slot 6 2
  have k (i : Fin 6) : e (r i) = v i := keep i
  obtain ⟨d,hd,typed,tail⟩ := data.2.2
  let t := Fin.lastCases (motive := fun _ => (V).Domain) d e
  let s := @Fin.castSucc 8
  let last := Fin.last 8
  have suc := (HenkinRebase.succ_at hM t (s (r 1)) last).mp hd.2
  have term := (term_at t (s (r 0)) (s (r 2)) (s (r 3)) (s (u 0))).mp typed
  have list := (table_at t (s (r 0)) last (s (r 2)) (s (r 3)) (s (u 1))).mp tail
  have con := (cons_at e (r 0) (u 0) (u 1) (r 4)).mp data.2.1
  have dw : (V).mem d (e (r 0)) := hd.1
  have hn : (V).mem (e (u 0)) (e (r 0)) ∧ (V).mem (e (u 1)) (e (r 0)) := data.1
  simp only [t,s,last,Fin.lastCases_last,Fin.lastCases_castSucc,k] at suc term list
  simp only [k] at con dw hn
  let env := w ::: A ::: d ::: a ::: Fin.elim0
  obtain rfl : d = a := SourceInterpretation.read env (SyntaxIndexLiftOrder.successor_injective (SourceInterpretation.zf hM env)
    0 1 2 3 (.hyp ((ConstructibleParameters.omega_at _ env 0).mpr ow)) (.hyp dw)
    (.hyp ((HenkinRebase.succ_at hM env 1 2).mpr suc)) (.hyp ((HenkinRebase.succ_at hM env 1 3).mpr su)))
  exact ⟨e (u 0),e (u 1),hn.1,hn.2,con,term,list⟩

include hM in
/-- Remove a named binder after any intervening scope growth. The tail is
read back from the physical list at the current stage. -/
theorem split_column {w z a A b name L names} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (aw : (V).mem a w) (su : (V).SuccessorOf A a)
    (cw : (V).mem name w) (tab : Table (M := M) w A z b L) (col : Column (M := M) w A b L (push (M := M) z name names)) :
    ∃ t D, (V).mem t w ∧ (V).mem D w ∧ Cons (M := M) w t D L ∧ Term (M := M) w z b t ∧
      NameTerm (M := M) w name b t ∧ Table (M := M) w a z b D ∧ Column (M := M) w a b D names := by
  obtain ⟨t,D,tw,dw,cap,tt,table⟩ := split_table hM ow su tab
  obtain ⟨actual,field,nt⟩ := col z (zero_below hM ow ez aw su) name cw (Or.inl ⟨rfl,rfl⟩)
  let v := w ::: t ::: D ::: L ::: z ::: actual ::: Fin.elim0
  have same : actual = t :=  SourceInterpretation.read v (StructuralListFieldCons.zero_point (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp tw) (.hyp dw) (.hyp ((cons_at v 0 1 2 3).mpr cap))
    (.hyp ez) (.hyp ((field_at v 0 3 4 5).mpr field)))
  refine ⟨t,D,tw,dw,cap,tt,same ▸ nt,table,?_⟩
  intro i hi c cn named
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have iw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive a aw i hi
  obtain ⟨j,sj,_⟩ := hw.1.2 i iw
  let u := w ::: i ::: a ::: j ::: A ::: Fin.elim0
  have inside := SourceInterpretation.read u (SyntaxIndexLiftOrder.successor_member (SourceInterpretation.zf hM u)
    0 1 2 3 4 (.hyp ((ConstructibleParameters.omega_at _ u 0).mpr ow)) (.hyp iw) (.hyp aw) (.hyp hi)
    (.hyp ((HenkinRebase.succ_at hM u 3 1).mpr sj)) (.hyp ((HenkinRebase.succ_at hM u 4 2).mpr su)))
  obtain ⟨q,fd,nameQ⟩ := col j inside c cn (Or.inr ⟨i,sj,named⟩)
  let e := w ::: t ::: D ::: L ::: i ::: j ::: q ::: Fin.elim0
  exact ⟨q,(field_at e 0 2 4 6).mp (SourceInterpretation.read e (StructuralListFieldCons.successor_forward (SourceInterpretation.zf hM e)
    0 1 2 3 4 5 6 (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) (.hyp tw) (.hyp dw) (.hyp iw)
    (.hyp ((HenkinRebase.succ_at hM e 5 4).mpr sj)) (.hyp ((cons_at e 0 1 2 3).mpr cap)) (.hyp ((field_at e 0 3 5 6).mpr fd)))),nameQ⟩

private theorem column_moved {w a b B D U names} (old : Column (M := M) w a b D names)
    (kept : HenkinQueryRebase.Retains (M := M) w a b B D U) : Column (M := M) w a B U names := by
  intro i hi c hc slot
  obtain ⟨t,field,nt⟩ := old i hi c hc slot
  exact kept i hi c hc t field nt

/-- Replace one actual Henkin opening (including its entire intervening scope
growth) by a single numerical substitution on the original operand. -/
theorem binder_tables (all_ : Bool) {w z a f b B A name raw x q out bound free}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (su : (V).SuccessorOf A a) (head : HenkinExistential.Quantified (M := M) all_ w x raw)
    (query : Direct (M := M) w z a f b raw q bound free) (actual : Instance hM all_ w z b q B name out) :
    ∃ U J L t Q, Mixed (M := M) w U J a f z B raw Q ∧ Cons (M := M) w t U L ∧ NameTerm (M := M) w name B t ∧
      Mixed (M := M) w L J A f z B x out ∧ Column (M := M) w a B U bound ∧
      Column (M := M) w A B L (push (M := M) z name bound) ∧ Column (M := M) w f B J free := by
  obtain ⟨D,S,run,colD,colS⟩ := query
  obtain ⟨_,u,one,t,moved,s₁,dst,named,move,inst⟩ := actual
  have ty := HenkinMixedHeads.typed run
  obtain ⟨Q,rq⟩ := HenkinRebase.rebase_exists hM ow ty (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM move)).1
    (HenkinRebase.origin_le hM ow move)
  obtain ⟨U,J,mix,keptU,keptJ⟩ := HenkinQueryRebase.transport hM ow run rq
  have tu := HenkinQuotientTruth.quantified_body_type hM all_ ow s₁ dst ty
  obtain ⟨_,ru,dst'⟩ := HenkinQuantifier.rebase_quantifier hM all_ ow s₁ tu ty dst rq
  obtain rfl := HenkinRebase.rebase_unique hM ow move ru
  obtain ⟨aw,tw,uw,L,cap,direct⟩ := at_cons hM all_ ow ez su head dst' mix inst
  exact ⟨U,J,L,t,Q,mix,cap,named,direct,column_moved colD keptU,
    column_cons hM ow ez aw su tw uw cap named (column_moved colD keptU),column_moved colS keptJ⟩

theorem binder (all_ : Bool) {w z a f b B A name raw x q out bound free}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (su : (V).SuccessorOf A a) (head : HenkinExistential.Quantified (M := M) all_ w x raw)
    (query : Direct (M := M) w z a f b raw q bound free) (actual : Instance hM all_ w z b q B name out) :
    Direct (M := M) w z A f B x out (push (M := M) z name bound) free := by
  obtain ⟨_,J,L,_,_,_,_,_,mix,_,left,right⟩ := binder_tables hM all_ ow ez su head query actual
  exact ⟨L,J,mix,left,right⟩

include hM in
theorem binary (kind : Fin 4) {w z a f b raw q l r X Y bound free} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (src : HenkinBinary.Head (M := M) kind w l r raw) (dst : HenkinBinary.Head (M := M) kind w X Y q)
    (query : Direct (M := M) w z a f b raw q bound free) :
    Direct (M := M) w z a f b l X bound free ∧ Direct (M := M) w z a f b r Y bound free := by
  obtain ⟨D,S,mix,bc,fc⟩ := query
  obtain ⟨l',r',head,left,right⟩ := HenkinMixedHeads.binary_kind hM kind ow src mix
  let v := w ::: l' ::: r' ::: X ::: Y ::: q ::: Fin.elim0
  have eq := SourceInterpretation.read v (SyntaxLogicalFields.binary_fields (SourceInterpretation.zf hM v) kind 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinBinary.head_at v kind 0 1 2 5).mpr head))
    (.hyp ((HenkinBinary.head_at v kind 0 3 4 5).mpr dst)))
  change l' = X ∧ r' = Y at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨⟨D,S,left,bc,fc⟩,D,S,right,bc,fc⟩

end PPAC.Migration.CheckerNamedOpening
