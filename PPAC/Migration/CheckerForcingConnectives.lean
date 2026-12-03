import PPAC.Migration.CheckerRelocatedQuery
import PPAC.Migration.HenkinMixedHeads
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingSourceDensityConstant
import PPAC.Migration.ForcingSeparationTrace

namespace PPAC.Migration.CheckerForcingConnectives
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms HenkinAssignment
open CheckerRelocatedQuery (Compiled compiled_at)
open SyntaxRenameQuerySyntax (of_eq)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private def binaryFields {k m} (kind : Fin 4) (order : Formula (k+2)) (dom : Formula (k+1))
    (w z f j a A n out x y X Y : Fin m) : Formula m :=
  ((Formula.mem x n).conj (.mem y n)).conj <| (ForcingCodeRecursion.compiled order dom w z f j a x X).conj <|
    (ForcingCodeRecursion.compiled order dom w z f j a y Y).conj (ForcingLogicalCode.binary kind order w a A f j X Y out)

private theorem binary_map {k m l} (kind : Fin 4) (order : Formula (k+2)) (dom : Formula (k+1))
    (w z f j a A n out x y X Y : Fin m) (r : Fin m → Fin l) :
    (binaryFields kind order dom w z f j a A n out x y X Y).rename r =
      binaryFields kind order dom (r w) (r z) (r f) (r j) (r a) (r A) (r n) (r out) (r x) (r y) (r X) (r Y) := by
  simp only [binaryFields,Source.Formula.rename,ForcingCodeRecursion.compiled_rename,ForcingLogicalCode.binary_rename]

private theorem binary_witness {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4)
    (order : Formula (k+2)) (dom : Formula (k+1)) (w z f j a A B C n out x y : Fin m)
    (ow : Derives Γ (OmegaSyntax.omega w)) (hn : Derives Γ (.mem n w))
    (one : Derives Γ (OmegaSyntax.successor A a)) (two : Derives Γ (OmegaSyntax.successor B A))
    (three : Derives Γ (OmegaSyntax.successor C B)) (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (run : Derives Γ (ForcingCodeRecursion.compiled order dom w z f j a n out)) :
    let r := @old m 2
    Derives Γ (existsMany 2 (binaryFields kind order dom (r w) (r z) (r f) (r j) (r a) (r A) (r n) (r out)
      (r x) (r y) (slot 2 0) (slot 2 1))) := by
  refine ForcingCodeBinary.with_compiled_childrenFor (ForcingAtomCode.originalTemplates order) zf kind order dom w z f j a A B C n out x y
    ow (NaturalOrderBasic.ordinal zf w n ow hn) one two three head run _ ?_
  intro l Δ s X Y obj move hsmall hx hy shape
  simp only [existsMany_rename,binary_map,lift_old,lift_slot]
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two X Y)
  rw [binary_map]
  simp only [assign_old,assign_slot]
  exact .conjI hsmall (.conjI hx (.conjI hy shape))

def BinaryOutput (kind : Fin 4) (order : Formula 42) (w a A f j X Y Q : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: a ::: A ::: f ::: j ::: X ::: Y ::: Q ::: Fin.elim0)
    (ForcingLogicalCode.binary kind order 0 1 2 3 4 5 6 7)

private theorem binary_at {m} (v : Fin m → (V).Domain) (kind : Fin 4) (order : Formula 42) (w a A f j X Y Q : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingLogicalCode.binary kind order w a A f j X Y Q) ↔
      BinaryOutput (M := M) kind order (v w) (v a) (v A) (v f) (v j) (v X) (v Y) (v Q) := by
  let r : Fin 8 → Fin m := w ::: a ::: A ::: f ::: j ::: X ::: Y ::: Q ::: Fin.elim0
  have move := ForcingLogicalCode.binary_rename kind order (0 : Fin 8) 1 2 3 4 5 6 7 r
  change _ = ForcingLogicalCode.binary kind order w a A f j X Y Q at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [BinaryOutput,r,map_cons,map_nil]

include hM in
theorem binary_codes {w z f j a n forced x y} (kind : Fin 4) (order : Formula 42) (dom : Formula 41)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (head : HenkinBinary.Head (M := M) kind w x y n) (run : Compiled (M := M) order dom w z f j a n forced) :
    (V).mem x n ∧ (V).mem y n ∧ ∃ A X Y, (V).SuccessorOf A a ∧ Compiled (M := M) order dom w z f j a x X ∧
      Compiled (M := M) order dom w z f j a y Y ∧ BinaryOutput (M := M) kind order w a A f j X Y forced := by
  let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨A,one⟩ := KP.exists_successor kp a
  obtain ⟨B,two⟩ := KP.exists_successor kp A
  obtain ⟨C,three⟩ := KP.exists_successor kp B
  let v := w ::: z ::: f ::: j ::: a ::: A ::: B ::: C ::: n ::: forced ::: x ::: y ::: Fin.elim0
  let ord := SourceInterpretation.zf hM v
  have result := SourceInterpretation.read v (binary_witness ord kind order dom 0 1 2 3 4 5 6 7 8 9 10 11
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp nw)
    (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr one)) (.hyp ((HenkinRebase.succ_at hM v 6 5).mpr two))
    (.hyp ((HenkinRebase.succ_at hM v 7 6).mpr three)) (.hyp ((HenkinBinary.head_at v kind 0 10 11 8).mpr head))
    (.hyp ((compiled_at v order dom 0 1 2 3 4 8 9).mpr run)))
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 2 result
  let r := @old 12 2
  let u := @slot 12 2
  have past (i : Fin 12) : e (r i) = v i := keep i
  have small : (V).mem (e (r 10)) (e (r 8)) ∧ (V).mem (e (r 11)) (e (r 8)) := row.1
  have leftRun := (compiled_at e order dom (r 0) (r 1) (r 2) (r 3) (r 4) (r 10) (u 0)).mp row.2.1
  have rightRun := (compiled_at e order dom (r 0) (r 1) (r 2) (r 3) (r 4) (r 11) (u 1)).mp row.2.2.1
  have form := (binary_at e kind order (r 0) (r 4) (r 5) (r 2) (r 3) (u 0) (u 1) (r 9)).mp row.2.2.2
  simp only [past] at small leftRun rightRun form
  exact ⟨small.1,small.2,A,e (u 0),e (u 1),one,leftRun,rightRun,form⟩

include hM in
/-- Peel the two genuine children, keeping the same source scope, original
compiler, and both numerical term tables at a conjunction. -/
theorem conjunction {w z f j a b n forced D S out x y}
    (order : Source.Formula 42) (dom : Source.Formula 41)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (head : HenkinBinary.Head (M := M) 0 w x y n)
    (run : Compiled (M := M) order dom w z f j a n forced) (mix : Mixed (M := M) w D S a f z b forced out) :
    (V).mem x n ∧ (V).mem y n ∧ ∃ forceLeft forceRight left right,
      Compiled (M := M) order dom w z f j a x forceLeft ∧ Compiled (M := M) order dom w z f j a y forceRight ∧
      Mixed (M := M) w D S a f z b forceLeft left ∧ Mixed (M := M) w D S a f z b forceRight right ∧
      HenkinBinary.Head (M := M) 0 w left right out := by
  obtain ⟨sx,sy,A,X,Y,_,leftRun,rightRun,code⟩ := binary_codes hM 0 order dom ow nw head run
  let v := w ::: a ::: A ::: f ::: j ::: X ::: Y ::: forced ::: Fin.elim0
  have form := (HenkinBinary.head_at v 0 0 5 6 7).mp code.1
  obtain ⟨left,right,parent,mx,my⟩ := HenkinMixedHeads.binary_kind hM 0 ow form mix
  exact ⟨sx,sy,X,Y,left,right,leftRun,rightRun,mx,my,parent⟩

def NegativeOutput (order : Formula 42) (w a A f j X Q : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: a ::: A ::: f ::: j ::: X ::: Q ::: Fin.elim0)
    (ForcingNegCode.compiled order 0 1 2 3 4 5 6)

theorem negative_at {m} (v : Fin m → (V).Domain) (order : Formula 42) (w a A f j X Q : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingNegCode.compiled order w a A f j X Q) ↔
      NegativeOutput (M := M) order (v w) (v a) (v A) (v f) (v j) (v X) (v Q) := by
  let r : Fin 7 → Fin m := w ::: a ::: A ::: f ::: j ::: X ::: Q ::: Fin.elim0
  have move := ForcingNegCode.compiled_rename order (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = ForcingNegCode.compiled order w a A f j X Q at move
  rw [←move,DefinableMinimaChoice.realize_rename]
  simp only [NegativeOutput,r,map_cons,map_nil]

/-- Read each tag through the precise AND and NEG nodes emitted by the donor.
At a biconditional the two implication programs have opposite argument order. -/
theorem fold_binary {α : Type} {order : Formula 42} {w a A f j X Y Q} (kind : Fin 4)
    (code : BinaryOutput (M := M) kind order w a A f j X Y Q)
    (P : (V).Domain → (α → Prop) → Prop) (left right : α → Prop) (hx : P X left) (hy : P Y right)
    (meet : ∀ x y n l r, HenkinBinary.Head (M := M) 0 w x y n → P x l → P y r → P n (fun i => l i ∧ r i))
    (neg : ∀ x n p, NegativeOutput (M := M) order w a A f j x n → P x p → P n (fun i => ¬ p i)) :
    P Q (fun i => ForcingSeparationTrace.binaryTruth kind (left i) (right i)) := by
  classical
  have implication {x y n} {l r : α → Prop} (h : BinaryOutput (M := M) 2 order w a A f j x y n)
      (hl : P x l) (hr : P y r) : P n (fun i => l i → r i) := by
    let v := w ::: a ::: A ::: f ::: j ::: x ::: y ::: n ::: Fin.elim0
    obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 2 (v := v) (p := ForcingLogicalCode.implicationData order
      (old 2 0) (old 2 1) (old 2 2) (old 2 3) (old 2 4) (old 2 5) (old 2 6) (old 2 7) (slot 2)) h
    let k := @old 8 2
    let u := @slot 8 2
    have keepK (i) : e (k i) = v i := keep i
    have notR := (negative_at e order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (u 0)).mp data.1
    have both := (HenkinBinary.head_at e 0 (k 0) (k 5) (u 0) (u 1)).mp data.2.1.1
    have no := (negative_at e order (k 0) (k 1) (k 2) (k 3) (k 4) (u 1) (k 7)).mp data.2.2
    simp only [keepK] at notR both no
    have hn := neg _ _ _ no (meet _ _ _ _ _ both hl (neg _ _ _ notR hr))
    have eq : (fun i => ¬ (l i ∧ ¬ r i)) = (fun i => l i → r i) := by
      funext i
      exact propext ⟨fun veto yes => Classical.byContradiction (fun miss => veto ⟨yes,miss⟩),fun h ⟨yes,miss⟩ => miss (h yes)⟩
    exact eq ▸ hn
  let v := w ::: a ::: A ::: f ::: j ::: X ::: Y ::: Q ::: Fin.elim0
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact meet X Y Q left right ((HenkinBinary.head_at v 0 0 5 6 7).mp code.1) hx hy
  · obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 3 (v := v) (p := ForcingLogicalCode.disjunctionData order
      (old 3 0) (old 3 1) (old 3 2) (old 3 3) (old 3 4) (old 3 5) (old 3 6) (old 3 7) (slot 3)) code
    let k := @old 8 3
    let u := @slot 8 3
    have keepK (i) : e (k i) = v i := keep i
    have nl := (negative_at e order (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (u 0)).mp data.1
    have nr := (negative_at e order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (u 1)).mp data.2.1
    have both := (HenkinBinary.head_at e 0 (k 0) (u 0) (u 1) (u 2)).mp data.2.2.1.1
    have no := (negative_at e order (k 0) (k 1) (k 2) (k 3) (k 4) (u 2) (k 7)).mp data.2.2.2
    simp only [keepK] at nl nr both no
    have h := neg _ _ _ no (meet _ _ _ _ _ both (neg _ _ _ nl hx) (neg _ _ _ nr hy))
    have eq : (fun i => ¬ (¬ left i ∧ ¬ right i)) = (fun i => left i ∨ right i) := by
      funext i
      exact propext ⟨fun no => Classical.byContradiction (fun miss => no ⟨fun l => miss (.inl l),fun r => miss (.inr r)⟩),
        fun h ⟨nl,nr⟩ => h.elim nl nr⟩
    exact eq ▸ h
  · exact implication code hx hy
  · obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 2 (v := v) (p := ForcingLogicalCode.biconditionalData order
      (old 2 0) (old 2 1) (old 2 2) (old 2 3) (old 2 4) (old 2 5) (old 2 6) (old 2 7) (slot 2)) code
    let k := @old 8 2
    let u := @slot 8 2
    have keepK (i) : e (k i) = v i := keep i
    have lr := (binary_at e 2 order (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (u 0)).mp data.1
    have rl := (binary_at e 2 order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 5) (u 1)).mp data.2.1
    have both := (HenkinBinary.head_at e 0 (k 0) (u 0) (u 1) (k 7)).mp data.2.2.1
    simp only [keepK] at lr rl both
    have h := meet _ _ _ _ _ both (implication lr hx hy) (implication rl hy hx)
    have eq : (fun i => (left i → right i) ∧ (right i → left i)) = (fun i => left i ↔ right i) := by
      funext i
      exact propext ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.mp,t.mpr⟩⟩
    exact eq ▸ h

def constant (value : Bool) : PureSyntaxQuotation.Fm [] [] := if value then .truth else .falsum

private theorem constant_head {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w n : Fin m) (value : Bool)
    (hw : Derives Γ (OmegaSyntax.omega w)) (head : Derives Γ (PureQuotationSyntax.formula (constant value) w n)) :
    Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag value) w Fin.elim0 n) := by
  cases value
  · exact OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w n Fin.elim0 hw (.eqRefl _) head
  · exact OriginalQuotationNodeFields.tree_to_constructor zf 1 [] w n Fin.elim0 hw (.eqRefl _) head

include hM in
/-- The two original constant instructions retain their code after compilation
and after the physical mixed query, at all internal arities. -/
theorem nullary {w z f j a b n forced D S out}
    (order : Formula 42) (dom : Formula 41) (value : Bool)
    (ow : ConstructibleParameters.omegaValue (V).mem w)
    (typed : HenkinRebase.Typed (M := M) w a z n) (head : HenkinAxioms.Quoted (M := M) (constant value) w n)
    (run : Compiled (M := M) order dom w z f j a n forced) (mix : Mixed (M := M) w D S a f z b forced out) :
    forced = n ∧ out = n := by
  let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨A,one⟩ := KP.exists_successor kp a
  obtain ⟨B,two⟩ := KP.exists_successor kp A
  obtain ⟨C,three⟩ := KP.exists_successor kp B
  let v := w ::: z ::: a ::: A ::: B ::: C ::: f ::: j ::: n ::: forced ::: b ::: D ::: S ::: out ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  exact SourceInterpretation.read v (ForcingSourceDensityConstant.output_code zf value order dom 0 1 2 3 4 5 6 7 8 9 1 10 11 12 13
    hw (.hyp ((HenkinRebase.typed_at v 0 2 1 8).mpr typed)) (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr one))
    (.hyp ((HenkinRebase.succ_at hM v 4 3).mpr two)) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr three))
    (constant_head zf 0 8 value hw (.hyp ((HenkinAxioms.quote_at v (constant value) 0 8).mpr head)))
    (.hyp ((compiled_at v order dom 0 1 6 7 2 8 9).mpr run)) (.hyp ((mixed_at v 0 11 12 2 6 1 10 9 13).mpr mix)))

theorem constant_truth {w z F H P T X E R b n} (d : HenkinCongruence.Data hM w z F H P T X E R)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : HenkinRelations.Reached hM H b)
    (value : Bool) (typed : HenkinRebase.Typed (M := M) w z b n)
    (head : HenkinAxioms.Quoted (M := M) (constant value) w n) :
    (V).PairMember (KuratowskiZF.interpretation hM) b n T ↔ value = true := by
  cases value with
  | false =>
    let v := w ::: n ::: F ::: Fin.elim0
    have eq : n = F := SourceInterpretation.read v (OriginalTreeQuotationUnique.tree_unique (SourceInterpretation.zf hM v)
      (PureSyntaxQuotation.Original.leaf 0) 0 1 2 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega))
      (.hyp ((HenkinAxioms.quote_at v (constant false) 0 1).mpr head)) (.hyp ((HenkinTrajectory.quote_at v 0 2).mpr qf)))
    subst n
    exact ⟨fun hit => False.elim (HenkinTheory.excludes_falsum hM d.omega qf d.carrier d.path d.theory b hit),by intro h; cases h⟩
  | true =>
    let v := w ::: z ::: b ::: n ::: Fin.elim0
    let zf := SourceInterpretation.zf hM v
    have hw : Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
      .hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)
    have proof := ForcingSourceDensityConstant.truth_proof zf 0 1 2 3 hw (.hyp d.zero)
      (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)) (constant_head zf 0 3 true hw
        (.hyp ((HenkinAxioms.quote_at v (constant true) 0 3).mpr head)))
    exact ⟨fun _ => rfl,fun _ => HenkinExistentialTruth.provable hM d reach typed ((proven_at v 0 1 2 3).mp (SourceInterpretation.read v proof))⟩

end PPAC.Migration.CheckerForcingConnectives
