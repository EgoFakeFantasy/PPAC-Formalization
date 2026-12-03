import PPAC.Migration.CheckerOpenTruth
import PPAC.Migration.CheckerAssignmentPullback
import PPAC.Migration.ForcingProofReification

namespace PPAC.Migration.CheckerOpenRules
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Quantifies (universal : Bool) (t a Q : (V).Domain) (P : (V).Domain → Prop) : Prop :=
  if universal then ∀ X u, (V).mem X Q → SetTheory.Internal.Senv_update_d I t a X u → P u
  else ∃ X u, (V).mem X Q ∧ SetTheory.Internal.Senv_update_d I t a X u ∧ P u

theorem quantifies_congr (universal : Bool) (t a Q : (V).Domain) {P R : (V).Domain → Prop}
    (agree : ∀ u, P u ↔ R u) : Quantifies hM universal t a Q P ↔ Quantifies hM universal t a Q R := by
  cases universal with
  | true =>
    constructor
    · exact fun h X u hx put => (agree u).mp (h X u hx put)
    · exact fun h X u hx put => (agree u).mpr (h X u hx put)
  | false =>
    constructor <;> rintro ⟨X,u,hx,put,hit⟩
    · exact ⟨X,u,hx,put,(agree u).mp hit⟩
    · exact ⟨X,u,hx,put,(agree u).mpr hit⟩

theorem reified_binder {w z a A n N c Q B t} (universal : Bool)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (ty : HenkinRebase.Typed (M := M) w a z N) (succ : (V).SuccessorOf A a)
    (head : HenkinExistential.Quantified (M := M) universal w n N)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    CheckerProgram.Read (M := M) true w z a z N c t ↔ Quantifies hM universal t a Q
      (fun u => CheckerProgram.Read (M := M) true w z A z n c u) := by
  cases universal with
  | false => exact CheckerQuotient.exists_reading hM ow ez ty succ head mdl fn
  | true => exact CheckerQuotient.universal_reading hM ow ez ty succ head mdl fn

theorem abstract_reading {m} (universal : Bool) (v : Fin m → (V).Domain) (w z a A one n body raw : Fin m) {c Q B t}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (succ : Source.Formula.Realize (V).mem v (OmegaSyntax.successor A a)) (unit : Source.Formula.Realize (V).mem v (OmegaSyntax.successor one z))
    (head : Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body raw))
    (step : Source.Formula.Realize (V).mem v (SyntaxTopFormulaSyntax.abstracted w z a one A n body))
    (child : HenkinRebase.Typed (M := M) (v w) (v z) (v A) (v n)) (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v raw))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) :
    Holds (M := M) (v w) (v z) (v a) (v raw) c t ↔
      Quantifies hM universal t (v a) Q (fun u => Holds (M := M) (v w) (v z) (v A) (v n) c u) := by
  obtain ⟨N,rn⟩ := total hM ow child
  obtain ⟨P,rp⟩ := total hM ow parent
  let e := N ::: P ::: v
  let r (j : Fin m) := j.succ.succ
  have carry {p : Source.Formula m} (h : Source.Formula.Realize (V).mem v p) := CheckerAtomReading.move (e := e) r (fun _ => rfl) h
  have law := SourceInterpretation.read e (ForcingProofReification.reification_commutes_with_quantifier
    (SourceInterpretation.zf hM e) universal (r w) (r z) (r a) (r A) (r one) (r n) (r body) (r raw) 0 1
    (.hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow)) (.hyp ((OmegaSyntax.empty_rename z r) ▸ carry ez))
    (.hyp ((OmegaSyntax.successor_rename A a r) ▸ carry succ)) (.hyp ((OmegaSyntax.successor_rename one z r) ▸ carry unit))
    (.hyp ((SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) ▸ carry head))
    (.hyp ((SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ r) ▸ carry step))
    (.hyp ((reified_at e (r w) (r z) (r A) (r n) 0).mpr rn)) (.hyp ((reified_at e (r w) (r z) (r a) (r raw) 1).mpr rp)))
  have bind := (HenkinExistential.quantified_at e universal (r w) 0 1).mp law
  have empty : ∀ i, ¬ (V).mem i (v z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  exact (hold_at hM ow rp).trans ((reified_binder hM universal ow empty (typed rp) ((HenkinRebase.succ_at hM v A a).mp succ)
    bind mdl fn).trans (quantifies_congr hM universal t (v a) Q (fun _ => (hold_at hM ow rn).symm)))

/-- Generalization uses the original abstract-top execution and the successor
of the child's free scope. Its assignment is exactly the updated parent. -/
theorem generalize {m} (v : Fin m → (V).Domain) (w z a A one n body raw : Fin m) {c Q B t}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (succ : Source.Formula.Realize (V).mem v (OmegaSyntax.successor A a)) (unit : Source.Formula.Realize (V).mem v (OmegaSyntax.successor one z))
    (head : Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.singleCode 9 w body raw))
    (step : Source.Formula.Realize (V).mem v (SyntaxTopFormulaSyntax.abstracted w z a one A n body))
    (child : HenkinRebase.Typed (M := M) (v w) (v z) (v A) (v n)) (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v raw))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q)
    (ih : ∀ u, (V).IsSetFunctionFromTo I u (v w) Q → Holds (M := M) (v w) (v z) (v A) (v n) c u) :
    Holds (M := M) (v w) (v z) (v a) (v raw) c t := by
  have rule := (abstract_reading hM true v w z a A one n body raw ow ez succ unit head step child parent mdl fn).mpr
  apply rule
  intro X u xQ up
  have aw := (HenkinRebase.natural_fields hM parent).1
  exact ih u (up.function_l I fn aw xQ)

/-- Mode 3 carries the original checked free-term list. In the pure membership
language each entry is a variable. The original code converts that list to
the same numerical graph through which the quotient assignment is pulled. -/
theorem substitute {m} (v : Fin m → (V).Domain) (w z a b L n N : Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (run : Source.Formula.Realize (V).mem v (FreeSubstProgramSyntax.executed w z a b L n N))
    (child : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v n)) (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v b) (v N))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I A (v w) Q)
    (ih : ∀ t, (V).mem t A → Holds (M := M) (v w) (v z) (v a) (v n) c t) :
    ∀ u, (V).mem u A → Holds (M := M) (v w) (v z) (v b) (v N) c u := by
  obtain ⟨P,rp⟩ := total hM ow child
  obtain ⟨F,rf⟩ := total hM ow parent
  let zf := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  have hw : Source.Derives Γ (OmegaSyntax.omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have list := Source.Derives.conjR (FreeSubstProgramValue.input_of_execution zf w z a b L n N hw (.hyp run))
  obtain ⟨R,conv⟩ := SourceInterpretation.read v (SyntaxFreeSubstCode.from_list zf w a b L hw list)
  let v₁ := Fin.lastCases (motive := fun _ => (V).Domain) R v
  have saved : Source.Formula.Realize (V).mem v₁ (SyntaxFreeSubstSyntax.codeConversion w.castSucc a.castSucc b.castSucc L.castSucc (Fin.last m)) := conv
  obtain ⟨fields,g,_,_,encoded⟩ := conv
  let old (i : Fin m) := i.castSucc.castSucc.castSucc
  let v₃ := Fin.lastCases (motive := fun _ => (V).Domain) g (Fin.lastCases (motive := fun _ => (V).Domain) fields v₁)
  have eg := (HenkinAtomicShift.encoded_at v₃ (old w) (Fin.last (m+2)) (old a) (old b) (Fin.last m).castSucc.castSucc).mp encoded
  let e := R ::: g ::: P ::: F ::: v
  let r (j : Fin m) := j.succ.succ.succ.succ
  let Δ := SourceInterpretation.valuation (V).mem e
  have carry {p : Source.Formula m} (h : Source.Formula.Realize (V).mem v p) := CheckerAtomReading.move (e := e) r (fun _ => rfl) h
  have atZero : Source.Derives Δ (OmegaSyntax.empty (r z)) := .hyp ((OmegaSyntax.empty_rename z r) ▸ carry ez)
  have atRun : Source.Derives Δ (FreeSubstProgramSyntax.executed (r w) (r z) (r a) (r b) (r L) (r n) (r N)) :=
    .hyp ((FreeSubstProgramSyntax.executed_rename _ _ _ _ _ _ _ r) ▸ carry run)
  let s : Fin (m+1) → Fin (m+4) := Fin.lastCases 0 r
  have keep (i : Fin (m+1)) : e (s i) = v₁ i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [s,v₁,Fin.lastCases_last]
      rfl
    · simp only [s,v₁,Fin.lastCases_castSucc]
      rfl
  have cv := CheckerAtomReading.move (v := v₁) (e := e) s keep saved
  rw [SyntaxFreeSubstSyntax.codeConversion_rename] at cv
  simp only [s,Fin.lastCases_last,Fin.lastCases_castSucc] at cv
  simp only [v₃,v₁,old,Fin.lastCases_last,Fin.lastCases_castSucc] at eg
  obtain ⟨S,idCode,renamed⟩ := SourceInterpretation.read e (ForcingProofReification.reification_commutes_with_mode3
    (SourceInterpretation.zf hM e) (r w) (r z) (r a) (r b) (r L) (r n) (r N) 2 3 0 1
    (.hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow)) atZero atRun (.hyp cv)
    (.hyp ((HenkinAtomicShift.encoded_at e (r w) 1 (r a) (r b) 0).mpr eg))
    (.hyp ((reified_at e (r w) (r z) (r a) (r n) 2).mpr rp)) (.hyp ((reified_at e (r w) (r z) (r b) (r N) 3).mpr rf)))
  let d := Fin.lastCases (motive := fun _ => (V).Domain) S e
  let up (i : Fin m) := (r i).castSucc
  let j := Fin.last (m+4)
  have rename := (CheckerRenameInduction.rename_at d (up w) (0 : Fin (m+4)).castSucc j (up a) (up z) (up b)
    (2 : Fin (m+4)).castSucc (3 : Fin (m+4)).castSucc).mp renamed
  obtain ⟨s₀,original,_⟩ := idCode
  let d₁ := Fin.lastCases (motive := fun _ => (V).Domain) s₀ d
  have es := (HenkinAtomicShift.encoded_at d₁ (up w).castSucc (Fin.last (m+5)) (up z).castSucc (up z).castSucc j.castSucc).mp original
  have empty : ∀ i, ¬ (V).mem i (v z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  have type : Source.Derives Δ (FormulaCodeSyntax.formulaCode (r w) 2 (r a) (r z)) :=
    .hyp ((HenkinRebase.typed_at e (r w) (r a) (r z) 2).mpr (typed rp))
  have pw := SourceInterpretation.read e (Source.Derives.conjL (FormulaCodeProperties.guards (r w) 2 (r a) (r z) type))
  intro u hu
  apply (hold_at hM ow rf).mpr
  simp only [d₁,d,up,j,Fin.lastCases_castSucc,Fin.lastCases_last] at es rename
  exact CheckerAssignmentPullback.transport hM ow empty pw eg es rename mdl fs (fun t ht => (hold_at hM ow rp).mp (ih t ht)) u hu

private theorem shift_at {m} (v : Fin m → (V).Domain) (w z a A n N : Fin m) (x : Fin 2 → Fin m) {c Q B space t u X}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ i, ¬ (V).mem i (v z)) (nw : (V).mem (v n) (v w))
    (data : Source.Formula.Realize (V).mem v (ForcingProofReification.reifiedBoundShiftData w z a A n N x))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space (v w) Q) (ht : (V).mem t space)
    (hu : (V).mem u space) (put : SetTheory.Internal.Senv_update_d I t (v a) X u) :
    CheckerProgram.Read (M := M) true (v w) (v z) (v a) (v z) (v n) c t ↔
      CheckerProgram.Read (M := M) true (v w) (v z) (v A) (v z) (v N) c u := by
  obtain ⟨⟨g,enc,shift⟩,⟨s,es,_⟩,ren⟩ := data
  let d := Fin.lastCases (motive := fun _ => (V).Domain) g v
  let e := Fin.lastCases (motive := fun _ => (V).Domain) s v
  have eg := (HenkinAtomicShift.encoded_at d w.castSucc (Fin.last m) a.castSucc A.castSucc (x 0).castSucc).mp enc
  have es' := (HenkinAtomicShift.encoded_at e w.castSucc (Fin.last m) z.castSucc z.castSucc (x 1).castSucc).mp es
  simp only [e,d,Fin.lastCases_castSucc,Fin.lastCases_last] at eg es'
  have aligned := CheckerSchemaPlacement.shift_assignment hM d w.castSucc a.castSucc A.castSucc (Fin.last m)
    (by simpa only [d,Fin.lastCases_castSucc] using ow) shift (by simpa only [d,Fin.lastCases_castSucc] using put)
  simp only [d,Fin.lastCases_last,Fin.lastCases_castSucc] at aligned
  exact CheckerRenameReading.preserves hM ow ez mdl fs (v n) nw (v a) (v A) g s (v (x 0)) (v (x 1)) (v N) t u eg es'
    ((CheckerRenameInduction.rename_at v w (x 0) (x 1) a z A n N).mp ren) aligned ht hu

theorem weakening_at {m} (v : Fin m → (V).Domain) (w z a A n N : Fin m) {c Q B space t u X}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (run : Source.Formula.Realize (V).mem v (WeakenFreeProgramSyntax.executed w z a A n N))
    (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v n)) (child : HenkinRebase.Typed (M := M) (v w) (v z) (v A) (v N))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space (v w) Q)
    (ht : (V).mem t space) (hu : (V).mem u space) (put : SetTheory.Internal.Senv_update_d I t (v a) X u) :
    Holds (M := M) (v w) (v z) (v a) (v n) c t ↔ Holds (M := M) (v w) (v z) (v A) (v N) c u := by
  obtain ⟨P,rp⟩ := total hM ow parent
  obtain ⟨F,rf⟩ := total hM ow child
  let e := P ::: F ::: v
  let r (j : Fin m) := j.succ.succ
  let Δ := SourceInterpretation.valuation (V).mem e
  have carry {p : Source.Formula m} (h : Source.Formula.Realize (V).mem v p) := CheckerAtomReading.move (e := e) r (fun _ => rfl) h
  have data := SourceInterpretation.read e (ForcingProofReification.reification_commutes_with_weakening
    (SourceInterpretation.zf hM e) (r w) (r z) (r a) (r A) (r n) (r N) 0 1 (.hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow))
    (.hyp ((OmegaSyntax.empty_rename z r) ▸ carry ez)) (.hyp ((WeakenFreeProgramSyntax.executed_rename _ _ _ _ _ _ r) ▸ carry run))
    (.hyp ((reified_at e (r w) (r z) (r a) (r n) 0).mpr rp)) (.hyp ((reified_at e (r w) (r z) (r A) (r N) 1).mpr rf)))
  have ty : Source.Derives Δ (FormulaCodeSyntax.formulaCode (r w) 0 (r a) (r z)) :=
    .hyp ((HenkinRebase.typed_at e (r w) (r a) (r z) 0).mpr (typed rp))
  have pw : (V).mem P (v w) := SourceInterpretation.read e (Source.Derives.conjL (FormulaCodeProperties.guards (r w) 0 (r a) (r z) ty))
  have zero : ∀ i, ¬ (V).mem i (v z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  let j := @HornBinderSyntax.old (m+2) 2
  obtain ⟨d,keep,fields⟩ := CheckerAtomReading.unpack 2 data
  have saved (i : Fin (m+2)) : d (j i) = e i := keep i
  have proof := shift_at (c := c) (Q := Q) (B := B) (space := space) (t := t) (u := u) (X := X) hM d (j (r w)) (j (r z))
    (j (r a)) (j (r A)) (j 0) (j 1) (HornBinderSyntax.slot 2)
  simp only [saved] at proof
  exact (hold_at hM ow rp).trans ((proof ow zero pw fields mdl fs ht hu put).trans (hold_at hM ow rf).symm)

theorem strengthen {m} (v : Fin m → (V).Domain) (w z a A n N : Fin m) {c Q B space}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (run : Source.Formula.Realize (V).mem v (WeakenFreeProgramSyntax.executed w z a A n N))
    (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v n)) (child : HenkinRebase.Typed (M := M) (v w) (v z) (v A) (v N))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space (v w) Q)
    (ih : ∀ u, (V).mem u space → Holds (M := M) (v w) (v z) (v A) (v N) c u) :
    ∀ t, (V).mem t space → Holds (M := M) (v w) (v z) (v a) (v n) c t := by
  intro t ht
  have aw := (HenkinRebase.natural_fields hM parent).1
  have ft := (fs t).mp ht
  obtain ⟨X,xQ,_⟩ := ft.2.2 (v a) aw
  obtain ⟨u,put,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ft aw xQ
  have hu := (fs u).mpr (put.function_l I ft aw xQ)
  exact (weakening_at hM v w z a A n N ow ez run parent child mdl fs ht hu put).mpr (ih u hu)

end PPAC.Migration.CheckerOpenRules
