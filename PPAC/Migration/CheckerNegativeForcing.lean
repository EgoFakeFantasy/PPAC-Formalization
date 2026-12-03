import PPAC.Migration.CheckerQuotient
import PPAC.Migration.CheckerRelocatedQuery
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.CheckerPointOpening
import PPAC.Migration.CheckerForcingConnectives
import PPAC.Migration.CheckerGuardTruth
import PPAC.Migration.ForcingGuardOpening
import PPAC.Migration.ForcingRawNegTail
import PPAC.Migration.CheckerGuardColumns

namespace PPAC.Migration.CheckerNegativeForcing
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms CheckerRelocatedQuery
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
attribute [local irreducible] NaturalRecursionSyntax.matrix FormulaCodeSyntax.formulaCode SyntaxNodeSyntax.constructor
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def childFields {m} (order : Source.Formula 42) (dom : Source.Formula 41)
    (w z f j a A n forced x child : Fin m) : Source.Formula m :=
  (.mem x n : Source.Formula m).conj ((ForcingCodeRecursion.compiled order dom w z f j a x child).conj
    (ForcingNegCode.compiled order w a A f j child forced))

private theorem childFields_map {m l} (order : Source.Formula 42) (dom : Source.Formula 41) (w z f j a A n forced x child : Fin m)
    (r : Fin m → Fin l) :
    (childFields order dom w z f j a A n forced x child).rename r =
      childFields order dom (r w) (r z) (r f) (r j) (r a) (r A) (r n) (r forced) (r x) (r child) := by
  simp only [childFields,Source.Formula.rename,ForcingCodeRecursion.compiled_rename,ForcingNegCode.compiled_rename]

private theorem child_witness {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (order : Source.Formula 42) (dom : Source.Formula 41)
    (w z f j a A B C n forced x : Fin m) (ow : Derives Γ (OmegaSyntax.omega w)) (nw : Derives Γ (.mem n w))
    (sa : Derives Γ (OmegaSyntax.successor A a)) (sb : Derives Γ (OmegaSyntax.successor B A)) (sc : Derives Γ (OmegaSyntax.successor C B))
    (hn : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x n)) (hr : Derives Γ (ForcingCodeRecursion.compiled order dom w z f j a n forced)) :
    let r := @Fin.castSucc m
    Derives Γ (.ex (childFields order dom (r w) (r z) (r f) (r j) (r a) (r A) (r n) (r forced) (r x) (Fin.last m))) := by
  refine ForcingCodeUnary.with_compiled_childFor (ForcingAtomCode.originalTemplates order) zf 0 order dom w z f j a A B C n forced x
    ow (NaturalOrderBasic.ordinal zf w n ow nw) sa sb sc hn hr _ ?_
  intro l Δ s child _ _ small run negative
  simp only [Source.Formula.rename,childFields_map,Source.Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]
  apply Derives.exI child
  simp only [Source.Formula.instantiate,childFields_map,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  exact .conjI small (.conjI run negative)

private def operands {m} (order : Source.Formula 42) (w a A f j X : Fin m) (nodes : Fin 5 → Fin m) : Source.Formula m :=
  (SyntaxMixedImageHead.head w A f (nodes 0) (nodes 1)).conj
    ((ForcingConditionRebind.compiled w a f A j X (nodes 2)).conj
      ((ForcingGuardCode.compiled false order w A f (nodes 1) (nodes 3)).conj
        (ForcingGuardCode.compiled true order w A f (nodes 1) (nodes 4))))

private theorem operands_map {m l} (order : Source.Formula 42) (w a A f j X : Fin m) (nodes : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (operands order w a A f j X nodes).rename r = operands order (r w) (r a) (r A) (r f) (r j) (r X) (r ∘ nodes) := by
  simp only [operands,Source.Formula.rename,SyntaxMixedImageHead.head_rename,ForcingConditionRebind.compiled_rename,
    ForcingGuardCode.compiled_rename,Function.comp_apply]

private abbrev nodeSlots (i : Fin 5) : Fin 11 := i.succ.succ.succ.succ.succ.succ

/-- The original compiler rebinds the condition in the child and constructs
both guards from the same new bound term. -/
def Operands (order : Source.Formula 42) (w a A f j X : (V).Domain) (nodes : Fin 5 → (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: a ::: A ::: f ::: j ::: X ::: nodes)
    (operands order 0 1 2 3 4 5 (nodeSlots))

private theorem operands_at {m} (v : Fin m → (V).Domain) (order : Source.Formula 42) (w a A f j X : Fin m) (nodes : Fin 5 → Fin m) :
    Source.Formula.Realize (V).mem v (operands order w a A f j X nodes) ↔
      Operands (M := M) order (v w) (v a) (v A) (v f) (v j) (v X) (v ∘ nodes) := by
  let r : Fin 11 → Fin m := w ::: a ::: A ::: f ::: j ::: X ::: nodes
  have eq : r ∘ nodeSlots = nodes := by funext i; rfl
  have move := operands_map order (0 : Fin 11) 1 2 3 4 5 (nodeSlots) r
  rw [eq] at move
  change _ = operands order w a A f j X nodes at move
  rw [← move,DefinableMinimaChoice.realize_rename]
  simp only [r,Operands,map_cons]
  rfl

def Shell (w forced : (V).Domain) (nodes : Fin 5 → (V).Domain) (arrows : Fin 4 → (V).Domain) :=
  HenkinTrajectory.QuotedFalse (M := M) w (arrows 0) ∧
  HenkinBinary.Head (M := M) 2 w (nodes 2) (arrows 0) (arrows 1) ∧
  HenkinBinary.Head (M := M) 2 w (nodes 4) (arrows 1) (arrows 2) ∧
  HenkinBinary.Head (M := M) 2 w (nodes 3) (arrows 2) (arrows 3) ∧
  HenkinExistential.Quantified (M := M) true w (arrows 3) forced

theorem decode {m} (v : Fin m → (V).Domain) (order : Source.Formula 42) (w a A f j X forced : Fin m)
    (raw : Source.Formula.Realize (V).mem v (ForcingNegCode.compiled order w a A f j X forced)) :
    ∃ nodes arrows, Operands (M := M) order (v w) (v a) (v A) (v f) (v j) (v X) nodes ∧ Shell (M := M) (v w) (v forced) nodes arrows := by
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 5 raw.2
  let r := @old m 5
  let u := @slot m 5
  have op := (operands_at e order (r w) (r a) (r A) (r f) (r j) (r X) u).mp
    ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1⟩
  obtain ⟨t,keep',frame⟩ := CheckerAtomReading.unpack 4 data.2.2.2.2
  let s := @old (m+5) 4
  let k := @slot (m+5) 4
  have falsum := (HenkinTrajectory.quote_at t (s (r w)) (k 0)).mp (SourceInterpretation.read t
    (OriginalQuotationNodeFields.tree_of_constructor 0 [] (s (r w)) (k 0) Fin.elim0 (.eqRefl _) (.hyp frame.1.1)))
  have neg := (HenkinBinary.head_at t 2 (s (r w)) (s (u 2)) (k 0) (k 1)).mp frame.2.1.1
  have order' := (HenkinBinary.head_at t 2 (s (r w)) (s (u 4)) (k 1) (k 2)).mp frame.2.2.1.1
  have member := (HenkinBinary.head_at t 2 (s (r w)) (s (u 3)) (k 2) (k 3)).mp frame.2.2.2.1.1
  have all_ := (HenkinExistential.quantified_at t true (s (r w)) (k 3) (s (r forced))).mp frame.2.2.2.2.1
  have same (i) : e (r i) = v i := keep i
  have same' (i) : t (s i) = e i := keep' i
  simp only [same',same] at op falsum neg order' member all_
  exact ⟨e ∘ u,t ∘ k,op,falsum,neg,order',member,all_⟩

include hM in
/-- From an actual numerical negative matrix and its actual compilation
recover the subformula, two order guards and the rebinding of the child. -/
theorem from_checked {w z f j a n forced x} (order : Source.Formula 42) (dom : Source.Formula 41)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (head : CheckerQuotient.NegationHead (M := M) w x n) (run : Compiled (M := M) order dom w z f j a n forced) :
    ∃ A child nodes arrows, (V).SuccessorOf A a ∧ (V).mem x n ∧ Compiled (M := M) order dom w z f j a x child ∧
      Operands (M := M) order w a A f j child nodes ∧ Shell (M := M) w forced nodes arrows := by
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨A,sa⟩ := KP.exists_successor kp a
  obtain ⟨B,sb⟩ := KP.exists_successor kp A
  obtain ⟨C,sc⟩ := KP.exists_successor kp B
  let v : Fin 11 → (V).Domain := w ::: z ::: f ::: j ::: a ::: A ::: B ::: C ::: n ::: forced ::: x ::: Fin.elim0
  let args : Fin 3 → Fin 11 := (0 : Fin 11) ::: 10 ::: 8 ::: Fin.elim0
  have hn := CheckerAtomReading.move (e := v) (v := w ::: x ::: n ::: Fin.elim0)
    (p := SyntaxLogicalSyntax.singleCode 4 0 1 2) args (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i) head
  rw [SyntaxLogicalSyntax.singleCode_rename] at hn
  have result := SourceInterpretation.read v (child_witness (SourceInterpretation.zf hM v) order dom 0 1 2 3 4 5 6 7 8 9 10
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp nw) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sa))
    (.hyp ((HenkinRebase.succ_at hM v 6 5).mpr sb)) (.hyp ((HenkinRebase.succ_at hM v 7 6).mpr sc)) (.hyp hn)
    (.hyp ((compiled_at v order dom 0 1 2 3 4 8 9).mpr run)))
  obtain ⟨child,sm,atChild,out⟩ := result
  let e := Fin.lastCases (motive := fun _ => (V).Domain) child v
  obtain ⟨nodes,arrows,op,shape⟩ := decode (M := M) e order 0 4 5 2 3 11 9 out
  exact ⟨A,child,nodes,arrows,sa,sm,(compiled_at e order dom 0 1 2 3 4 10 11).mp atChild,op,shape⟩

private theorem fixed_false {w F y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (ops : List (CheckerPointOpening.Operation (V).Domain))
    (move : CheckerPointOpening.run hM w ops F y) : y = F := by
  induction ops with
  | nil => exact move.symm
  | cons op rest ih =>
    obtain ⟨u,first,tail⟩ := move
    have same : u = F := by
      cases op with
      | mixed => exact HenkinMixedHeads.falsum hM ow qf first
      | rebase => exact (HenkinTheory.false_fixed hM ow qf first).symm
    exact ih (same ▸ tail)

theorem split_arrow {w z F H P T X E R b x y n q} (d : HenkinCongruence.Data hM w z F H P T X E R)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rb : HenkinRelations.Reached hM H b)
    (head : HenkinBinary.Head (M := M) 2 w x y n) (ops : List (CheckerPointOpening.Operation (V).Domain))
    (path : CheckerPointOpening.run hM w ops n q) (typed : HenkinRebase.Typed (M := M) w z b q) :
    ∃ u v, CheckerPointOpening.run hM w ops x u ∧ CheckerPointOpening.run hM w ops y v ∧
      HenkinRebase.Typed (M := M) w z b v ∧ ((V).PairMember I b q T ↔ ((V).PairMember I b u T → (V).PairMember I b v T)) := by
  obtain ⟨u,v,atHead,lu,rv⟩ := CheckerPointOpening.binary hM 2 d.omega d.zero head ops path
  obtain ⟨tu,tv⟩ := CheckerPointOpening.binary_types hM 2 d.omega atHead typed
  exact ⟨u,v,lu,rv,tv,HenkinImplicationTruth.iff_imp hM d qf rb tu tv typed atHead⟩

/-- Read the three implications of the original negative forcing program
at the very same opened name, including its two guards and rebound child. -/
theorem at_opening {w z F H P T X E R stage forced nodes arrows q} (d : HenkinCongruence.Data hM w z F H P T X E R)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rb : HenkinRelations.Reached hM H stage)
    (shell : Shell (M := M) w forced nodes arrows) (ops : List (CheckerPointOpening.Operation (V).Domain))
    (path : CheckerPointOpening.run hM w ops (arrows 3) q) (typed : HenkinRebase.Typed (M := M) w z stage q) :
    ∃ member order child, CheckerPointOpening.run hM w ops (nodes 3) member ∧ CheckerPointOpening.run hM w ops (nodes 4) order ∧
      CheckerPointOpening.run hM w ops (nodes 2) child ∧ ((V).PairMember I stage q T ↔
        ((V).PairMember I stage member T → (V).PairMember I stage order T → ¬ (V).PairMember I stage child T)) := by
  obtain ⟨quoted,h₁,h₂,h₃,_⟩ := shell
  obtain ⟨member,i,first,tail,ti,r₁⟩ := split_arrow hM d qf rb h₃ ops path typed
  obtain ⟨order,j,second,rest,tj,r₂⟩ := split_arrow hM d qf rb h₂ ops tail ti
  obtain ⟨child,bot,third,terminal,tb,r₃⟩ := split_arrow hM d qf rb h₁ ops rest tj
  have same := fixed_false hM d.omega quoted ops terminal
  let v := w ::: bot ::: Fin.elim0
  have quotedBot : HenkinTrajectory.QuotedFalse (M := M) w bot :=
    Eq.mp (congrArg (fun t => HenkinTrajectory.QuotedFalse (M := M) w t) same.symm) quoted
  have qb := (HenkinAxioms.quote_at v (CheckerForcingConnectives.constant false) 0 1).mp
    ((HenkinTrajectory.quote_at v 0 1).mpr quotedBot)
  have empty : ¬ (V).PairMember I stage bot T := fun yes => Bool.noConfusion
    ((CheckerForcingConnectives.constant_truth hM d qf rb false tb qb).mp yes)
  refine ⟨member,order,child,first,second,third,r₁.trans ?_⟩
  exact imp_congr_right fun _ => r₂.trans (imp_congr_right fun _ => r₃.trans
    ⟨fun implies positive => empty (implies positive),fun no positive => False.elim (no positive)⟩)

open HenkinAssignment CheckerGuardTruth
open Project (fo_bound_variable)

private theorem guard_layout (isOrder : Bool) (order : Source.Formula 42) :
    ForcingAtomicMonoImages.routedQuote (Fin.natAdd 42) (Fin.castAdd 1) (ForcingGuardCode.template isOrder order) =
      Syntax.formula (fun i => .fvar (fo_bound_variable i)) (ForcingGuardCode.sourceTemplate isOrder order) := by
  rw [ForcingGuardCode.template_source,ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingGuardCode.sourceTemplate isOrder order))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp only [Fin.lastCases_castSucc,FirstOrder.Term.substituteMapped,ForcingRelationSource.mapping_at]
    rfl

include hM in
private theorem singleton_field {m} (v : Fin m → (V).Domain) (w z t S : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Num (M := M) 0 (v z))
    (tree : Source.Formula.Realize (V).mem v (SyntaxForestSyntax.forest 1 w (fun _ => t) S)) :
    Field (M := M) (v w) (v S) (v z) (v t) := by
  apply (field_at v w S z t).mp
  apply SourceInterpretation.read v
  exact .impE (.conjR (SyntaxForestFieldValues.field_at (SourceInterpretation.zf hM v) 1 w
    (fun _ => t) S 0 z t (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp tree)
    (.hyp ((num_at v 0 z).mpr ez)))) (.eqRefl t)

include hM in
private theorem direct_column {m} (v : Fin m → (V).Domain) (w z f b term S one raw out : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Num (M := M) 0 (v z))
    (direct : Source.Formula.Realize (V).mem v (ForcingGuardOpening.direct w z f b term S one raw out)) :
    ∃ L, Field (M := M) (v w) L (v z) (v term) ∧
      Mixed (M := M) (v w) L (v S) (v one) (v f) (v z) (v b) (v raw) (v out) := by
  obtain ⟨L,forest,run⟩ := direct
  let e := Fin.lastCases (motive := fun _ => (V).Domain) L v
  let r := @Fin.castSucc m
  let k := Fin.last m
  have old (i) : e (r i) = v i := Fin.lastCases_castSucc ..
  have field := singleton_field hM e (r w) (r z) (r term) k ((old w).symm ▸ ow) ((old z).symm ▸ ez) forest
  have row := (mixed_at e (r w) k (r S) (r one) (r f) (r z) (r b) (r raw) (r out)).mp run
  exact ⟨L,by simpa only [old,e,k,Fin.lastCases_last] using field,
    by simpa only [old,e,k,Fin.lastCases_last] using row⟩

include hM in
private theorem compiled_column {m} (v : Fin m → (V).Domain) (isOrder : Bool) (order : Source.Formula 42)
    (w z f b term S A head guard out : Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (ez : Num (M := M) 0 (v z)) (record : Source.Formula.Realize (V).mem v
      (ForcingGuardOpening.result isOrder order w z f b term S A head guard out)) :
    ∃ one raw L, Num (M := M) 1 one ∧ HenkinAxioms.Quoted (M := M) (ForcingGuardCode.template isOrder order) (v w) raw ∧
      Field (M := M) (v w) L (v z) (v term) ∧ Mixed (M := M) (v w) L (v S) one (v f) (v z) (v b) raw (v out) := by
  obtain ⟨e,keep,rec⟩ := CheckerAtomReading.unpack (E := (V).mem) (v := v)
    (p := ForcingGuardOpening.body isOrder order w z f b term S A head guard out) 4 record
  let r := @old m 4
  let k := @slot m 4
  have oldAt (i) : e (r i) = v i := keep i
  have num := (num_at e 1 (k 0)).mp rec.1.1
  have quote := (HenkinAxioms.quote_at e (ForcingGuardCode.template isOrder order) (r w) (k 1)).mp rec.1.2.1.1
  obtain ⟨L,field,run⟩ := direct_column hM e (r w) (r z) (r f) (r b) (r term) (r S) (k 0) (k 1) (r out)
    ((oldAt w).symm ▸ ow) ((oldAt z).symm ▸ ez) rec.2
  refine ⟨e (k 0),e (k 1),L,num,?_,?_,?_⟩
  · exact (oldAt w) ▸ quote
  · simpa only [oldAt] using field
  · simpa only [oldAt] using run

/-- Read a guard on its actual mixed column. The new bound term denotes
the specified condition and the free column still denotes the caller's
forty parameters, condition set and old condition. -/
theorem guard_at_column {m} (v : Fin m → (V).Domain) (isOrder : Bool) (order : Source.Formula 42)
    (w z A f b D S head term guard out : Fin m) {F H P T X E R K B ne rep}
    (d : HenkinCongruence.Data hM (v w) (v z) F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) (v w) F)
    (rs : HenkinRelations.Reached hM H (v b)) (nf : Num (M := M) 42 (v f))
    (values : Fin 43 → {x // (V).mem x K})
    (names : NamedTable hM (v w) E (v b) (v S) (fun i : Fin 42 => (values i.castSucc).val))
    (var : Source.Formula.Realize (V).mem v (SyntaxVariableSyntax.code true w z head)) (inside : (V).mem (v z) (v A))
    (first : Field (M := M) (v w) (v D) (v z) (v term)) (nw : (V).mem rep (v w))
    (name : HenkinAtoms.NameTerm (M := M) (v w) rep (v b) (v term)) (eqr : (V).PairMember I rep (values 42).val E)
    (code : Source.Formula.Realize (V).mem v (ForcingGuardCode.compiled isOrder order w A f head guard))
    (run : Mixed (M := M) (v w) (v D) (v S) (v A) (v f) (v z) (v b) (v guard) (v out)) :
    (V).PairMember I (v b) (v out) T ↔ Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem values
      (ForcingGuardCode.sourceTemplate isOrder order) := by
  let zf := SourceInterpretation.zf hM v
  have record := ForcingGuardOpening.from_lifted_at (k := 40) zf isOrder order w z A f z b D S head term guard out
    (.hyp ((ConstructibleParameters.omega_at _ v w).mpr d.omega)) (.hyp ((num_at v 0 z).mpr d.zero))
    (.hyp var) (.hyp inside) (.hyp ((field_at v w D z term).mpr first)) (.hyp code) (.hyp ((mixed_at v w D S A f z b guard out).mpr run))
  obtain ⟨one,raw,L,num,quote,atZero,mixed⟩ := compiled_column hM v isOrder order w z f b term S A head guard out
    d.omega d.zero (SourceInterpretation.read v record)
  refine source_tables hM (n := 1) (k := 42) (ne := ne) d quot qf rs (ForcingGuardCode.template isOrder order)
    (ForcingGuardCode.sourceTemplate isOrder order) (guard_layout isOrder order) values num nf ?_ names quote mixed
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨rep,v term,nw,name,eqr,?_⟩
  intro j hj
  have same : j = v z := (ModelTransfer.extensionality hM).eq_of_same_members j (v z)
    (fun x => ⟨fun hx => (hj x hx).elim,fun hx => (d.zero x hx).elim⟩)
  exact same.symm ▸ atZero

/-- Interpret both actual operands returned by the negative compiler with
one permanent name for the new bound entry and the same 42 free values. -/
theorem guards {w z a A f j raw F H P T X E R K B ne b D S term rep member extension}
    (d : HenkinCongruence.Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (rs : HenkinRelations.Reached hM H b)
    (order : Source.Formula 42) (nodes : Fin 5 → (V).Domain) (code : Operands (M := M) order w a A f j raw nodes)
    (nf : Num (M := M) 42 f) (values : Fin 43 → {x // (V).mem x K})
    (names : NamedTable hM w E b S (fun i : Fin 42 => (values i.castSucc).val)) (inside : (V).mem z A)
    (first : Field (M := M) w D z term) (nw : (V).mem rep w) (nt : NameTerm (M := M) w rep b term)
    (eqr : (V).PairMember I rep (values 42).val E)
    (memRun : Mixed (M := M) w D S A f z b (nodes 3) member)
    (orderRun : Mixed (M := M) w D S A f z b (nodes 4) extension) :
    let mem := (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem
    ((V).PairMember I b member T ↔ Source.Formula.Realize mem values (ForcingGuardCode.sourceTemplate false order)) ∧
    ((V).PairMember I b extension T ↔ Source.Formula.Realize mem values (ForcingGuardCode.sourceTemplate true order)) := by
  let v : Fin 18 → (V).Domain := z ::: b ::: D ::: S ::: term ::: member ::: extension ::: w ::: a ::: A ::: f ::: j ::: raw ::: nodes
  let cols (i : Fin 5) : Fin 18 := i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have path := (operands_at v order 7 8 9 10 11 12 cols).mpr code
  have empty : ∀ x, ¬ (V).mem x (nodes 0) := path.1.1
  have same : nodes 0 = z := (ModelTransfer.extensionality hM).eq_of_same_members _ _
    (fun x => ⟨fun hx => (empty x hx).elim,fun hx => (d.zero x hx).elim⟩)
  have bound : VariableCode (M := M) true w (nodes 0) (nodes 1) :=
    (variable_at v true 7 (cols 0) (cols 1)).mp path.1.2.1
  have atZero : VariableCode (M := M) true w z (nodes 1) :=
    Eq.mp (congrArg (fun index => VariableCode (M := M) true w index (nodes 1)) same) bound
  have var := (variable_at v true 7 0 (cols 1)).mpr atZero
  exact ⟨guard_at_column hM v false order 7 0 9 10 1 2 3 (cols 1) 4 (cols 3) 5 d quot qf rs nf values names
      var inside first nw nt eqr path.2.2.1 memRun,
    guard_at_column hM v true order 7 0 9 10 1 2 3 (cols 1) 4 (cols 4) 6 d quot qf rs nf values names
      var inside first nw nt eqr path.2.2.2 orderRun⟩

def replaced (w f z b S j t J : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: f ::: z ::: b ::: S ::: j ::: t ::: J ::: Fin.elim0)
    (ForcingReflexiveImages.replacement 0 1 2 3 4 5 6 7)

theorem replaced_at {m} (v : Fin m → (V).Domain) (w f z b S j t J : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingReflexiveImages.replacement w f z b S j t J) ↔
      replaced (M := M) (v w) (v f) (v z) (v b) (v S) (v j) (v t) (v J) := by
  let r : Fin 8 → Fin m := w ::: f ::: z ::: b ::: S ::: j ::: t ::: J ::: Fin.elim0
  have eq := ForcingReflexiveImages.replacement_rename (0 : Fin 8) 1 2 3 4 5 6 7 r
  change _ = ForcingReflexiveImages.replacement w f z b S j t J at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,replaced,map_cons,map_nil]

private theorem new_field {w f z b S j t J i u} (rep : replaced (M := M) w f z b S j t J) (inside : (V).mem i f) :
    Field (M := M) w J i u ↔ (i = j ∧ u = t) ∨ (i ≠ j ∧ Field (M := M) w S i u) := by
  let v : Fin 10 → (V).Domain := w ::: f ::: z ::: b ::: S ::: j ::: t ::: J ::: i ::: u ::: Fin.elim0
  have checked := SourceInterpretation.read v (ForcingReflexiveImages.field_iff 0 1 2 3 4 5 6 7 8 9
    (Γ := SourceInterpretation.valuation (V).mem v) (.hyp ((replaced_at v 0 1 2 3 4 5 6 7).mpr rep)) (.hyp inside))
  have l := field_at v 0 7 8 9
  have r := field_at v 0 4 8 9
  constructor
  · intro h
    rcases checked.1 (l.mpr h) with hit | old
    · exact Or.inl hit
    · exact Or.inr ⟨old.1,r.mp old.2⟩
  · intro h
    apply l.mp
    apply checked.2
    rcases h with hit | old
    · exact Or.inl hit
    · exact Or.inr ⟨old.1,r.mpr old.2⟩

theorem new_names {w E f z b S j t J c new old} {params : Fin 41 → (V).Domain}
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 j)
    (repl : replaced (M := M) w f z b S j t J) (previous : NamedTable hM w E b S (SymmetricQuotient.appendValue old params))
    (cw : (V).mem c w) (nt : NameTerm (M := M) w c b t) (eqr : (V).PairMember I c new E) :
    NamedTable hM w E b J (SymmetricQuotient.appendValue new params) := by
  have lt {k l : Nat} {i n : (V).Domain} (less : k < l) (ik : Num (M := M) k i) (nl : Num (M := M) l n) : (V).mem i n := by
    let v : Fin 2 → (V).Domain := i ::: n ::: Fin.elim0
    exact SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) k l less 0 1
      (.hyp ((num_at v k 0).mpr ik)) (.hyp ((num_at v l 1).mpr nl)))
  intro i
  refine Fin.lastCases ?_ (fun k : Fin 41 => ?_) i
  · refine ⟨c,t,cw,nt,eqr,?_⟩
    intro v nv
    let a := v ::: j ::: Fin.elim0
    have eq : v = j := SourceInterpretation.read a (SyntaxNumerals.unique (SourceInterpretation.zf hM a) 41 0 1
      (.hyp ((num_at a 41 0).mpr nv)) (.hyp ((num_at a 41 1).mpr nj)))
    exact (new_field repl (lt (by decide : 41 < 42) nv nf)).mpr (Or.inl ⟨eq,rfl⟩)
  · obtain ⟨d,u,dw,nu,eqr',field⟩ := previous k.castSucc
    refine ⟨d,u,dw,nu,?_,?_⟩
    · simpa only [SymmetricQuotient.appendValue,Fin.lastCases_castSucc] using eqr'
    intro v nv
    have earlier := lt k.isLt nv nj
    have distinct : v ≠ j := by
      intro e
      exact KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) j (e ▸ earlier)
    exact (new_field repl (lt k.castSucc.isLt nv nf)).mpr (Or.inr ⟨distinct,field v nv⟩)

/-- Cancel the compiler's condition rebinding on the same opened result.
The bound column reverts to its original tail, and only free slot 41 is
overwritten by the new condition's permanent name. -/
theorem rebound_child {w z a A f j raw b U L S t c point old out E}
    (order : Source.Formula 42) (nodes : Fin 5 → (V).Domain) (code : Operands (M := M) order w a A f j raw nodes)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 j)
    (bound : Table (M := M) w a z b U) (free : Table (M := M) w f z b S)
    (cap : CheckerNamedOpening.Cons (M := M) w t U L) (term : Term (M := M) w z b t)
    (cw : (V).mem c w) (name : NameTerm (M := M) w c b t) (eqr : (V).PairMember I c point E)
    (params : Fin 41 → (V).Domain) (previous : NamedTable hM w E b S (SymmetricQuotient.appendValue old params))
    (child : Mixed (M := M) w L S A f z b (nodes 2) out) :
    ∃ J, NamedTable hM w E b J (SymmetricQuotient.appendValue point params) ∧ Mixed (M := M) w U J a f z b raw out := by
  let v : Fin 18 → (V).Domain := w ::: z ::: a ::: A ::: f ::: j ::: b ::: U ::: L ::: S ::: t ::: raw ::: out ::: nodes
  let cols (i : Fin 5) : Fin 18 := i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have ops := (operands_at v order 0 2 3 4 5 11 cols).mpr code
  obtain ⟨J,hr⟩ := SourceInterpretation.read v (ForcingReflexiveImages.exists_replacement (SourceInterpretation.zf hM v)
    0 4 1 6 9 5 10 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp ((table_at v 0 4 1 6 9).mpr free)) (.hyp ((term_at v 0 1 6 10).mpr term)))
  let e : Fin 19 → (V).Domain := Fin.lastCases J v
  let r := @Fin.castSucc 18
  have repl := (replaced_at e 0 4 1 6 9 5 10 18).mp hr
  have moved := CheckerAtomReading.move (e := e) (v := v) r
    (fun i => by simp only [e,r,Fin.lastCases_castSucc]) ops.2.1
  rw [ForcingConditionRebind.compiled_rename] at moved
  have result := SourceInterpretation.read e (ForcingRawNegTail.query_after_update (SourceInterpretation.zf hM e)
    0 1 2 3 4 6 7 8 9 5 10 18 11 (r (cols 2)) 12 (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
    (.hyp ((num_at e 0 1).mpr ez)) (.hyp ((term_at e 0 1 6 10).mpr term)) (.hyp ((CheckerNamedOpening.cons_at e 0 10 7 8).mpr cap))
    (.hyp hr) (.hyp moved) (.hyp ((mixed_at e 0 8 9 3 4 1 6 (r (cols 2)) 12).mpr child))
    (.conjI (.hyp ((table_at e 0 2 1 6 7).mpr bound)) (ForcingReflexiveImages.target_type 0 4 1 6 9 5 10 18 (.hyp hr))))
  exact ⟨J,new_names hM nf nj repl previous cw name eqr,(mixed_at e 0 7 18 2 4 1 6 11 12).mp result⟩

end PPAC.Migration.CheckerNegativeForcing
