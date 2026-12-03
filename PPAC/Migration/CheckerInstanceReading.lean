import PPAC.Migration.CheckerInstanceMatrix

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open HenkinAssignment HenkinOpeningFrame HenkinExistentialTruth HenkinIndex HenkinAtomicShift CheckerRenameInduction ForcingProofInstantiation
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons


def TermValue (w a term t X : (V).Domain) := ∃ i p, (V).mem i a ∧ VariableCode (M := M) false w i term ∧
  (V).mem p a ∧ Index (M := M) w p a i ∧ (V).PairMember I p X t

theorem term_value {w z a term t Q} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (ty : Term (M := M) w z a term) (fn : (V).IsSetFunctionFromTo I t w Q) :
    ∃ X, (V).mem X Q ∧ TermValue hM w a term t X := by
  let v := w ::: z ::: a ::: term ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zero : Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,show v 1 = z from rfl] using ez
  obtain ⟨i,ia,free⟩ := SourceInterpretation.read v (EmptyBoundFreeInputs.term_free (Γ := Γ) 0 1 2 3 (.hyp zero) (.hyp ((term_at v 0 1 2 3).mpr ty)))
  let d := Fin.lastCases (motive := fun _ => (V).Domain) i v
  have idx := (variable_at d false 0 4 3).mp free
  have aw : (V).mem a w := ty.1.2
  obtain ⟨p,pa,atI⟩ := location hM ow aw (show (V).mem i a from ia)
  have pw := ((ForcingSeparationTrace.source_omega hM v 0 ow).isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive _ aw _ pa
  obtain ⟨X,xQ,hit⟩ := fn.2.2 p pw
  exact ⟨X,xQ,i,p,ia,idx,pa,atI,hit⟩

theorem Matrix.instance_read {w z a one body term inst c Q B space t u X}
    (f : Matrix (M := M) w z a one body) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (su : (V).SuccessorOf one z) (tb : HenkinRebase.Typed (M := M) w one a body)
    (instantiated : Inst (M := M) w z a one term body inst) (ti : HenkinRebase.Typed (M := M) w z a inst)
    (value : TermValue hM w a term t X) (put : SetTheory.Internal.Senv_update_d I t a X u)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) (ht : (V).mem t space) (hu : (V).mem u space) :
    CheckerProgram.Read (M := M) true w z f.A z f.code c u ↔ Holds (M := M) w z a inst c t := by
  obtain ⟨i,p,ia,termCode,pa,idx,px⟩ := value
  obtain ⟨R,reif⟩ := total hM ow ti
  let v : Fin 19 → (V).Domain :=
    w ::: z ::: a ::: one ::: f.A ::: f.parent ::: f.reified ::: body ::: f.K ::: f.H ::: f.code ::: term ::: inst ::: R ::: i ::: f.tab
  let tab (j : Fin 4) : Fin 19 := ⟨15+j.val,by omega⟩
  have tv (j : Fin 4) : v (tab j) = f.tab j := by
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  let Γ := SourceInterpretation.valuation (V).mem v
  let E := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have aw := (HenkinRebase.natural_fields hM ti).1
  have maps := SourceInterpretation.read v (index_map_exists E 0 2 4 14 omega (.hyp aw) (.hyp ia) (.hyp ((HenkinRebase.succ_at hM v 4 2).mpr f.successor)))
  let r := @HornBinderSyntax.old 19 4
  let s := @HornBinderSyntax.slot 19 4
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 4 maps
  have save (j : Fin 19) : e (r j) = v j := keep j
  let E' := SourceInterpretation.zf hM e
  let Δ := SourceInterpretation.valuation (V).mem e
  have omega' : Source.Derives Δ (OmegaSyntax.omega (r 0)) := .hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr ((save 0) ▸ ow))
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r 1)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save,show v 1 = z from rfl] using ez
  have raw := instance_rename E' (r 0) (r 1) (r 2) (r 4) (r 3) (r 5) (r 6) (r 11) (r 14) (r 7) (r 12) (r 13) (r 8) (r 9) (r 10)
    (s 0) (s 1) (s 2) (s 3) (r ∘ tab) omega' (.hyp empty)
  have packet := (tables_at (M := M) e (r 0) (r 1) (r 2) (r 5) (r 6) (r ∘ tab)).mpr
  have columns : e ∘ (r ∘ tab) = f.tab := funext (fun j => (save (tab j)).trans (tv j))
  rw [columns,save,save,save,save,save] at packet
  have lf := (lift_at (M := M) e (r 0) ((r ∘ tab) 2) ((r ∘ tab) 3) (r 1) (r 2) (r 2) (r 1) (r 3) (r 4) (r 8) (r 9)).mpr
  simp only [Function.comp_apply,save,tv] at lf
  have one := (HenkinRebase.succ_at hM e (r 3) (r 1)).mpr (by simp only [save]; exact su)
  have sa := (HenkinRebase.succ_at hM e (r 4) (r 2)).mpr (by simp only [save]; exact f.successor)
  have bty := (HenkinRebase.typed_at e (r 0) (r 3) (r 2) (r 7)).mpr (by simp only [save]; exact tb)
  have mx := (mixed_at e (r 0) (r 8) (r 9) (r 3) (r 2) (r 4) (r 1) (r 7) (r 10)).mpr (by simp only [save]; exact f.mixed)
  have step := (inst_at e (r 0) (r 1) (r 2) (r 3) (r 11) (r 7) (r 12)).mpr (by simp only [save]; exact instantiated)
  have rr := (reified_at e (r 0) (r 1) (r 2) (r 12) (r 13)).mpr (by simp only [save]; exact reif)
  have var := (variable_at e false (r 0) (r 14) (r 11)).mpr (by simp only [save]; exact termCode)
  obtain ⟨J,idcode,rename⟩ := SourceInterpretation.read e (raw (.hyp sa) (.hyp one) (.hyp bty) (.hyp (packet f.tables)) (.hyp (lf f.lift))
    (.hyp mx) (.hyp step) (.hyp rr) (.hyp (show (V).mem (e (r 14)) (e (r 2)) from by rw [save,save]; exact ia)) (.hyp var)
    (.hyp data.1) (.hyp data.2.1) (.hyp data.2.2.1) (.hyp data.2.2.2))
  let d := Fin.lastCases (motive := fun _ => (V).Domain) J e
  let old := @Fin.castSucc 23
  let j := Fin.last 23
  have ren := (rename_at d (old (r 0)) (old (s 2)) j (old (r 4)) (old (r 1)) (old (r 2)) (old (r 10)) (old (r 13))).mp rename
  obtain ⟨g,eg,_⟩ := idcode
  let d' := Fin.lastCases (motive := fun _ => (V).Domain) g d
  have idg := (encoded_at d' (old (r 0)).castSucc (Fin.last 24) (old (r 1)).castSucc (old (r 1)).castSucc j.castSucc).mp eg
  have map := (encoded_at e (r 0) (s 3) (r 4) (r 2) (s 2)).mp data.2.2.2
  have align := map_aligned (M := M) (p := p) (t := t) (u := u) (X := X) hM e (r 0) (r 1) (r 2) (r 4) (r 14) s
  simp only [save] at align map
  simp only [d',d,old,j,Fin.lastCases_last,Fin.lastCases_castSucc,save] at idg ren
  have agree := CheckerRenameReading.preserves hM ow ez mdl fs f.code (HenkinRebase.natural_fields hM (HenkinMixedHeads.typed f.mixed)).2
    f.A a (e (s 3)) g (e (s 2)) J R u t map idg ren (align ow ez f.successor ia data pa idx px put) hu ht
  exact agree.trans (hold_at hM ow reif).symm

end PPAC.Migration.CheckerLogicalBinding
