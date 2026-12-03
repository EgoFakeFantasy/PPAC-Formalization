import PPAC.Migration.CheckerNegativeForcing
import PPAC.Migration.CheckerGuardAssignment

namespace PPAC.Migration.CheckerQuantifiedForcing
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations
open CheckerRelocatedQuery (Compiled compiled_at)
open CheckerGuardTruth (NamedTable)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def emitted {m} (all_ : Bool) (order : Formula 42) (dom : Formula 41) (w a A B C f j x n : Fin m) : Formula m :=
  if all_ then ForcingLogicalCode.universal order dom w a A B C f j x n else ForcingExistCode.compiled order dom w a A B C f j x n

private theorem emitted_map {m l} (all_ : Bool) (order : Formula 42) (dom : Formula 41) (w a A B C f j x n : Fin m) (r : Fin m → Fin l) :
    (emitted all_ order dom w a A B C f j x n).rename r = emitted all_ order dom (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r x) (r n) := by
  cases all_
  · exact ForcingExistCode.compiled_rename ..
  · exact ForcingLogicalCode.universal_rename ..

def Output (all_ : Bool) (order : Formula 42) (dom : Formula 41) (w a A B C f j x n : (V).Domain) :=
  Formula.Realize (V).mem (w ::: a ::: A ::: B ::: C ::: f ::: j ::: x ::: n ::: Fin.elim0) (emitted all_ order dom 0 1 2 3 4 5 6 7 8)

private theorem output_at {m} (v : Fin m → (V).Domain) (all_ : Bool) (order : Formula 42) (dom : Formula 41)
    (w a A B C f j x n : Fin m) : Formula.Realize (V).mem v (emitted all_ order dom w a A B C f j x n) ↔
      Output (M := M) all_ order dom (v w) (v a) (v A) (v B) (v C) (v f) (v j) (v x) (v n) := by
  let r : Fin 9 → Fin m := w ::: a ::: A ::: B ::: C ::: f ::: j ::: x ::: n ::: Fin.elim0
  have move := emitted_map all_ order dom (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = emitted all_ order dom w a A B C f j x n at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [Output,r,map_cons,map_nil]

private def childFields {m} (all_ : Bool) (order : Formula 42) (dom : Formula 41) (w z a A B C f j x n raw forced : Fin m) : Formula m :=
  (.mem x n : Formula m).conj ((ForcingCodeRecursion.compiled order dom w z f j A x raw).conj
    (emitted all_ order dom w a A B C f j raw forced))

private theorem childFields_map {m l} (all_ : Bool) (order : Formula 42) (dom : Formula 41)
    (w z a A B C f j x n raw forced : Fin m) (r : Fin m → Fin l) :
    (childFields all_ order dom w z a A B C f j x n raw forced).rename r =
      childFields all_ order dom (r w) (r z) (r a) (r A) (r B) (r C) (r f) (r j) (r x) (r n) (r raw) (r forced) := by
  simp only [childFields,Source.Formula.rename,ForcingCodeRecursion.compiled_rename,emitted_map]

private theorem child_at_root {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (all_ : Bool) (order : Formula 42) (dom : Formula 41)
    (w z a A B C f j x n forced : Fin m) (ow : Derives Γ (OmegaSyntax.omega w)) (nw : Derives Γ (.mem n w))
    (hA : Derives Γ (OmegaSyntax.successor A a)) (hB : Derives Γ (OmegaSyntax.successor B A)) (hC : Derives Γ (OmegaSyntax.successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all_) w x n))
    (code : Derives Γ (ForcingCodeRecursion.compiled order dom w z f j a n forced)) :
    let s := @Fin.castSucc m
    Derives Γ (.ex (childFields all_ order dom (s w) (s z) (s a) (s A) (s B) (s C) (s f) (s j) (s x) (s n) (Fin.last m) (s forced))) := by
  cases all_ <;>
    first
    | apply ForcingCodeUnary.with_compiled_childFor (ForcingAtomCode.originalTemplates order) zf 2 order dom w z f j a A B C n forced x
        ow (NaturalOrderBasic.ordinal zf w n ow nw) hA hB hC head code
    | apply ForcingCodeUnary.with_compiled_childFor (ForcingAtomCode.originalTemplates order) zf 1 order dom w z f j a A B C n forced x
        ow (NaturalOrderBasic.ordinal zf w n ow nw) hA hB hC head code
  all_goals
    intro l Δ r raw _ _ small sub emit
    simp only [Source.Formula.rename,childFields_map,Source.Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]
    apply Derives.exI raw
    simp only [Source.Formula.instantiate,childFields_map,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
    exact .conjI small (.conjI sub emit)

include hM in
theorem from_checked {w z a A f j x n forced} (all_ : Bool) (order : Formula 42) (dom : Formula 41)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w) (sA : (V).SuccessorOf A a)
    (head : HenkinExistential.Quantified (M := M) all_ w x n) (compiled : Compiled (M := M) order dom w z f j a n forced) :
    ∃ B C raw, (V).SuccessorOf B A ∧ (V).SuccessorOf C B ∧ (V).mem x n ∧ Compiled (M := M) order dom w z f j A x raw ∧
      Output (M := M) all_ order dom w a A B C f j raw forced := by
  let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨B,sB⟩ := KP.exists_successor kp A
  obtain ⟨C,sC⟩ := KP.exists_successor kp B
  let v := w ::: z ::: a ::: A ::: B ::: C ::: f ::: j ::: x ::: n ::: forced ::: Fin.elim0
  obtain ⟨raw,small,sub,shape⟩ := SourceInterpretation.read v (child_at_root (SourceInterpretation.zf hM v) all_ order dom 0 1 2 3 4 5 6 7 8 9 10
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp nw) (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr sA))
    (.hyp ((HenkinRebase.succ_at hM v 4 3).mpr sB)) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr sC))
    (.hyp ((HenkinExistential.quantified_at v all_ 0 8 9).mpr head)) (.hyp ((compiled_at v order dom 0 1 6 7 2 9 10).mpr compiled)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) raw v
  exact ⟨B,C,raw,sB,sC,small,(compiled_at e order dom 0 1 6 7 3 8 11).mp sub,(output_at e all_ order dom 0 2 3 4 5 6 7 11 10).mp shape⟩

def Guard (bit : Bool) (order : Formula 42) (w a f head raw : (V).Domain) :=
  Formula.Realize (V).mem (w ::: a ::: f ::: head ::: raw ::: Fin.elim0) (ForcingGuardCode.compiled bit order 0 1 2 3 4)

theorem guard_at {m} (v : Fin m → (V).Domain) (bit : Bool) (order : Formula 42) (w a f head raw : Fin m) :
    Formula.Realize (V).mem v (ForcingGuardCode.compiled bit order w a f head raw) ↔ Guard (M := M) bit order (v w) (v a) (v f) (v head) (v raw) := by
  let r : Fin 5 → Fin m := w ::: a ::: f ::: head ::: raw ::: Fin.elim0
  have move := ForcingGuardCode.compiled_rename bit order (0 : Fin 5) 1 2 3 4 r
  change _ = ForcingGuardCode.compiled bit order w a f head raw at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [Guard,r,map_cons,map_nil]

def Rebind  (w a f A j x raw : (V).Domain) :=
  Formula.Realize (V).mem (w ::: a ::: f ::: A ::: j ::: x ::: raw ::: Fin.elim0) (ForcingConditionRebind.compiled 0 1 2 3 4 5 6)

theorem rebind_at {m} (v : Fin m → (V).Domain)  (w a f A j x raw : Fin m) :
    Formula.Realize (V).mem v (ForcingConditionRebind.compiled w a f A j x raw) ↔ Rebind (M := M)  (v w) (v a) (v f) (v A) (v j) (v x) (v raw) := by
  let r : Fin 7 → Fin m := w ::: a ::: f ::: A ::: j ::: x ::: raw ::: Fin.elim0
  have move := ForcingConditionRebind.compiled_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = ForcingConditionRebind.compiled w a f A j x raw at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [Rebind,r,map_cons,map_nil]

def Child  (w a A B C f j x raw : (V).Domain) :=
  Formula.Realize (V).mem (w ::: a ::: A ::: B ::: C ::: f ::: j ::: x ::: raw ::: Fin.elim0) (ForcingExistChildCode.compiled 0 1 2 3 4 5 6 7 8)

theorem child_at {m} (v : Fin m → (V).Domain)  (w a A B C f j x raw : Fin m) :
    Formula.Realize (V).mem v (ForcingExistChildCode.compiled w a A B C f j x raw) ↔ Child (M := M)  (v w) (v a) (v A) (v B) (v C) (v f) (v j) (v x) (v raw) := by
  let r : Fin 9 → Fin m := w ::: a ::: A ::: B ::: C ::: f ::: j ::: x ::: raw ::: Fin.elim0
  have move := ForcingExistChildCode.compiled_rename (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = ForcingExistChildCode.compiled w a A B C f j x raw at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [Child,r,map_cons,map_nil]

/-- The emitted guards and operand keep their original scopes q, r and x. -/
structure ExistParts (order : Formula 42) (dom : Formula 41) (w z a A B C f j raw forced : (V).Domain) where
  nodes : Fin 8 → (V).Domain
  spine : Fin 7 → (V).Domain
  top : VariableCode (M := M) true w z (nodes 1)
  qMember : Guard (M := M) false order w A f (nodes 1) (nodes 2)
  qOrder : Guard (M := M) true order w A f (nodes 1) (nodes 3)
  rMember : Guard (M := M) false order w B f (nodes 1) (nodes 4)
  reference : (V).Domain
  reversed : (V).Domain
  qTop : VariableCode (M := M) true w z reference
  reversedOrder : Guard (M := M) true (ForcingExistGuardsCode.reverseOrder order) w A f reference reversed
  rOrder : Rebind (M := M) w A f B j reversed (nodes 5)
  domain : Guard (M := M) true (ForcingExistGuardsCode.domainOrder dom) w C f (nodes 1) (nodes 6)
  child : Child (M := M) w a A B C f j raw (nodes 7)
  head0 : HenkinBinary.Head (M := M) 0 w (nodes 6) (nodes 7) (spine 0)
  head1 : HenkinExistential.Quantified (M := M) false w (spine 0) (spine 1)
  head2 : HenkinBinary.Head (M := M) 0 w (nodes 5) (spine 1) (spine 2)
  head3 : HenkinBinary.Head (M := M) 0 w (nodes 4) (spine 2) (spine 3)
  head4 : HenkinExistential.Quantified (M := M) false w (spine 3) (spine 4)
  head5 : HenkinBinary.Head (M := M) 2 w (nodes 3) (spine 4) (spine 5)
  head6 : HenkinBinary.Head (M := M) 2 w (nodes 2) (spine 5) (spine 6)
  head7 : HenkinExistential.Quantified (M := M) true w (spine 6) forced

include hM in
private theorem zero_term {m} (v : Fin m → (V).Domain) (w a f z0 h : Fin m) {z : (V).Domain} (ez : ∀ x, ¬ (V).mem x z)
    (code : Formula.Realize (V).mem v (SyntaxMixedImageHead.head w a f z0 h)) : VariableCode (M := M) true (v w) z (v h) := by
  have empty := (num_at v 0 z0).mp code.1
  have same := (ModelTransfer.extensionality hM).eq_of_same_members (v z0) z (fun t => ⟨fun h => (empty t h).elim,fun h => (ez t h).elim⟩)
  exact Eq.mp (congrArg (fun k => VariableCode (M := M) true (v w) k (v h)) same) ((variable_at v true w z0 h).mp code.2.1)

include hM in
theorem decode {order dom w z a A B C f j raw forced} (ez : ∀ x, ¬ (V).mem x z)
    (output : Output (M := M) false order dom w a A B C f j raw forced) :
    Nonempty (ExistParts (M := M) order dom w z a A B C f j raw forced) := by
  let v := w ::: a ::: A ::: B ::: C ::: f ::: j ::: raw ::: forced ::: Fin.elim0
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 8 (v := v) (p := ForcingExistCode.body order dom 0 1 2 3 4 5 6 7 8) output.2
  let r := @old 9 8
  let u := @slot 9 8
  have same (i : Fin 9) : e (r i) = v i := keep i
  have top := zero_term hM e (r 0) (r 4) (r 5) (u 0) (u 1) ez row.1
  have qm := (guard_at e false order (r 0) (r 2) (r 5) (u 1) (u 2)).mp row.2.1
  have qo := (guard_at e true order (r 0) (r 2) (r 5) (u 1) (u 3)).mp row.2.2.1
  have rm := (guard_at e false order (r 0) (r 3) (r 5) (u 1) (u 4)).mp row.2.2.2.1
  have domQ := (guard_at e true (ForcingExistGuardsCode.domainOrder dom) (r 0) (r 4) (r 5) (u 1) (u 6)).mp row.2.2.2.2.2.1
  have operand := (child_at e (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (u 7)).mp row.2.2.2.2.2.2.1
  obtain ⟨t,retained,inner⟩ := CheckerAtomReading.unpack 3 row.2.2.2.2.1.2
  let s := @old 17 3
  let k := @slot 17 3
  have same' (i : Fin 17) : t (s i) = e i := retained i
  have top' := zero_term hM t (s (r 0)) (s (r 2)) (s (r 5)) (k 0) (k 1) ez inner.1
  have reverse := (guard_at t true (ForcingExistGuardsCode.reverseOrder order) (s (r 0)) (s (r 2)) (s (r 5)) (k 1) (k 2)).mp inner.2.1
  have bind := (rebind_at t (s (r 0)) (s (r 2)) (s (r 5)) (s (r 3)) (s (r 6)) (k 2) (s (u 5))).mp inner.2.2
  obtain ⟨env,fixed,shape⟩ := CheckerAtomReading.unpack 7 row.2.2.2.2.2.2.2
  let l := @old 17 7
  let n := @slot 17 7
  have same'' (i : Fin 17) : env (l i) = e i := fixed i
  have h₀ := (HenkinBinary.head_at env 0 (l (r 0)) (l (u 6)) (l (u 7)) (n 0)).mp shape.1.1
  have h₁ := (HenkinExistential.quantified_at env false (l (r 0)) (n 0) (n 1)).mp shape.2.1.1
  have h₂ := (HenkinBinary.head_at env 0 (l (r 0)) (l (u 5)) (n 1) (n 2)).mp shape.2.2.1.1
  have h₃ := (HenkinBinary.head_at env 0 (l (r 0)) (l (u 4)) (n 2) (n 3)).mp shape.2.2.2.1.1
  have h₄ := (HenkinExistential.quantified_at env false (l (r 0)) (n 3) (n 4)).mp shape.2.2.2.2.1.1
  have h₅ := (HenkinBinary.head_at env 2 (l (r 0)) (l (u 3)) (n 4) (n 5)).mp shape.2.2.2.2.2.1.1
  have h₆ := (HenkinBinary.head_at env 2 (l (r 0)) (l (u 2)) (n 5) (n 6)).mp shape.2.2.2.2.2.2.1.1
  have h₇ := (HenkinExistential.quantified_at env true (l (r 0)) (n 6) (l (r 8))).mp shape.2.2.2.2.2.2.2.1
  simp only [same] at top qm qo rm domQ operand
  simp only [same',same] at top' reverse bind
  simp only [same'',same] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨⟨e ∘ u,env ∘ n,top,qm,qo,rm,t (k 1),t (k 2),top',reverse,bind,domQ,operand,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩⟩

theorem read_guard {w z F H P T X E R K B ne a f b D S h term raw out rep} (bit : Bool) (order : Formula 42)
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (reach : Reached hM H b) (nf : Num (M := M) 42 f) (values : Fin 43 → {x // (V).mem x K})
    (free : NamedTable hM w E b S (fun i : Fin 42 => (values i.castSucc).val))
    (zero : VariableCode (M := M) true w z h) (inside : (V).mem z a)
    (field : Field (M := M) w D z term) (rw' : (V).mem rep w) (termName : NameTerm (M := M) w rep b term)
    (eqr : (V).PairMember I rep (values 42).val E) (code : Guard (M := M) bit order w a f h raw)
    (mix : Mixed (M := M) w D S a f z b raw out) :
    (V).PairMember I b out T ↔ Formula.Realize (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem values
      (ForcingGuardCode.sourceTemplate bit order) := by
  let v := w ::: z ::: a ::: f ::: b ::: D ::: S ::: h ::: term ::: raw ::: out ::: Fin.elim0
  exact CheckerNegativeForcing.guard_at_column hM v bit order 0 1 2 3 4 5 6 7 8 9 10 d quot qf reach nf values free
    ((variable_at v true 0 1 7).mpr zero) inside field rw' termName eqr ((guard_at v bit order 0 2 3 7 9).mpr code) mix

theorem replacement {w f z b S j term rep new old E} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 j) (free : Table (M := M) w f z b S)
    (typed : Term (M := M) w z b term) (cw : (V).mem rep w) (name : NameTerm (M := M) w rep b term)
    (eqr : (V).PairMember I rep new E) (ps : Fin 41 → (V).Domain) (named : NamedTable hM w E b S (SymmetricQuotient.appendValue old ps)) :
    ∃ J, CheckerNegativeForcing.replaced (M := M) w f z b S j term J ∧ NamedTable hM w E b J (SymmetricQuotient.appendValue new ps) := by
  let v := w ::: f ::: z ::: b ::: S ::: j ::: term ::: Fin.elim0
  obtain ⟨J,update⟩ := SourceInterpretation.read v (ForcingReflexiveImages.exists_replacement (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 6 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((table_at v 0 1 2 3 4).mpr free))
    (.hyp ((term_at v 0 2 3 6).mpr typed)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) J v
  have atJ := (CheckerNegativeForcing.replaced_at e 0 1 2 3 4 5 6 7).mp update
  exact ⟨J,atJ,CheckerNegativeForcing.new_names hM nf nj atJ named cw name eqr⟩

include hM in
theorem at_rebind {w z a A f j b D L S J x code out term} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (ty : Term (M := M) w z b term) (cons : CheckerNamedOpening.Cons (M := M) w term D L)
    (bound : Table (M := M) w a z b D) (update : CheckerNegativeForcing.replaced (M := M) w f z b S j term J)
    (emit : Rebind (M := M) w a f A j x code) (mix : Mixed (M := M) w L S A f z b code out) :
    Mixed (M := M) w D J a f z b x out := by
  let v := w ::: z ::: a ::: A ::: f ::: j ::: b ::: D ::: L ::: S ::: J ::: x ::: code ::: out ::: term ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have repl : Derives (SourceInterpretation.valuation (V).mem v) (ForcingReflexiveImages.replacement 0 4 1 6 9 5 14 10) :=
    .hyp ((CheckerNegativeForcing.replaced_at v 0 4 1 6 9 5 14 10).mpr update)
  exact (mixed_at v 0 7 10 2 4 1 6 11 13).mp (SourceInterpretation.read v (ForcingRawNegTail.query_after_update zf
    0 1 2 3 4 6 7 8 9 5 14 10 11 12 13 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp ((num_at v 0 1).mpr ez)) (.hyp ((term_at v 0 1 6 14).mpr ty)) (.hyp ((CheckerNamedOpening.cons_at v 0 14 7 8).mpr cons))
    repl (.hyp ((rebind_at v 0 2 4 3 5 11 12).mpr emit)) (.hyp ((mixed_at v 0 8 9 3 4 1 6 12 13).mpr mix))
    (.conjI (.hyp ((table_at v 0 2 1 6 7).mpr bound)) (ForcingReflexiveImages.target_type 0 4 1 6 9 5 14 10 repl))))

/-- The donor implements universal quantification by complementing its child,
forcing an existential at the outer width, and complementing that result. -/
theorem universal_parts {order dom w a A B C f j raw forced} (code : Output (M := M) true order dom w a A B C f j raw forced) :
    ∃ opposite someCode, CheckerForcingConnectives.NegativeOutput (M := M) order w A B f j raw opposite ∧
      Output (M := M) false order dom w a A B C f j opposite someCode ∧
      CheckerForcingConnectives.NegativeOutput (M := M) order w a A f j someCode forced := by
  let v := w ::: a ::: A ::: B ::: C ::: f ::: j ::: raw ::: forced ::: Fin.elim0
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 2 (v := v) code
  let r := @old 9 2
  let u := @slot 9 2
  have same (i : Fin 9) : e (r i) = v i := keep i
  have left := (CheckerForcingConnectives.negative_at e order (r 0) (r 2) (r 3) (r 5) (r 6) (r 7) (u 0)).mp data.1
  have middle := (output_at e false order dom (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (u 0) (u 1)).mp data.2.1
  have right := (CheckerForcingConnectives.negative_at e order (r 0) (r 1) (r 2) (r 5) (r 6) (u 1) (r 8)).mp data.2.2
  simp only [same] at left middle right
  exact ⟨e (u 0),e (u 1),left,middle,right⟩

end PPAC.Migration.CheckerQuantifiedForcing
